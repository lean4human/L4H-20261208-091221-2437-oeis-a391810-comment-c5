import Target
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/- The Laurent coefficient bridge and divisor-sum proof are adapted from
   D5/S3/ArithSums/HannaLaurentRowSums.lean and HannaLaurentDivisorFormula.lean
   in TrureTuring commit 319003fd4fb142c40fd66dcc33ac1295944461b1.
   The inverse simplification in negative_boundary is handled by field_simp. -/

open scoped BigOperators
open HahnSeries

/-- The Laurent monomial with coefficient one. -/
private noncomputable def z (k : ℤ) : LaurentSeries ℚ := single k 1

/-- The literal summand, with integer powers interpreted in the Laurent field. -/
private noncomputable def summand (n : ℕ) (k : ℤ) : LaurentSeries ℚ :=
  z k * (1 - z k) ^ ((n : ℤ) + k)

private theorem z_ne_zero (k : ℤ) : z k ≠ 0 := single_ne_zero (by norm_num)

private theorem order_inv (f : LaurentSeries ℚ) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

private theorem order_zpow (f : LaurentSeries ℚ) (hf : f ≠ 0) (a : ℤ) :
    (f ^ a).order = a * f.order := by
  cases a with
  | ofNat a => simp [zpow_natCast, order_pow, nsmul_eq_mul]
  | negSucc a =>
    rw [zpow_negSucc, order_inv _ (pow_ne_zero _ hf), order_pow]
    simp [Int.negSucc_eq]
    ring

private theorem binomial_order (k : ℤ) (hk : k ≠ 0) :
    (1 - z k).order = min 0 k := by
  have htop : (1 - z k).orderTop = (min 0 k : ℤ) := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [sub_eq_add_neg, orderTop_add_eq_right]
      · simp [z, orderTop_neg, orderTop_single, min_eq_right h.le]
      · simp only [orderTop_one, orderTop_neg, z, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
    · rw [orderTop_sub]
      · simp [min_eq_left h.le]
      · simp only [orderTop_one, z, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
  have hne : 1 - z k ≠ 0 := by
    intro he
    rw [he, orderTop_zero] at htop
    exact WithTop.top_ne_coe htop
  exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero hne).trans htop)

private theorem binomial_ne_zero (k : ℤ) (hk : k ≠ 0) : 1 - z k ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℚ => f.coeff k) h
  simp [z, hk, coeff_one, coeff_single] at hc

/-- The exact order of every nonzero-index rational summand. -/
private theorem summand_order (n : ℕ) (k : ℤ) (hk : k ≠ 0) :
    (summand n k).order = k + ((n : ℤ) + k) * min 0 k := by
  rw [summand, order_mul (z_ne_zero k) (zpow_ne_zero _ (binomial_ne_zero k hk)),
    order_zpow _ (binomial_ne_zero k hk), binomial_order k hk]
  simp [z, order_single]

private theorem summand_zero (n : ℕ) (hn : 0 < n) : summand n 0 = 0 := by
  simp [summand, z, zpow_natCast, hn.ne']

/-- The bilateral support has a uniform lower bound. -/
private theorem summand_lower_bound (n : ℕ) (hn : 0 < n) (k d : ℤ)
    (hd : (summand n k).coeff d ≠ 0) : -((n : ℤ) + 1)^2 ≤ d := by
  have hk : k ≠ 0 := by intro h; subst k; simp [summand_zero n hn] at hd
  have ho := order_le_of_coeff_ne_zero hd
  rw [summand_order n k hk] at ho
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [min_eq_right hk.le] at ho
    nlinarith [sq_nonneg (k + (n : ℤ) + 1), sq_nonneg k]
  · rw [min_eq_left hk.le] at ho
    nlinarith [sq_nonneg ((n : ℤ) + 1)]

/-- Only finitely many outer indices contribute to any fixed coefficient. -/
private theorem coefficient_finite (n : ℕ) (hn : 0 < n) (d : ℤ) :
    {k : ℤ | (summand n k).coeff d ≠ 0}.Finite := by
  apply (Set.finite_Icc (-((n : ℤ) + d.natAbs + 2)) (d.natAbs + 1)).subset
  intro k hd
  have hk : k ≠ 0 := by intro h; subst k; simp [summand_zero n hn] at hd
  have ho := order_le_of_coeff_ne_zero hd
  rw [summand_order n k hk] at ho
  have habs : d ≤ (d.natAbs : ℤ) := Int.le_natAbs
  have habs0 : (0 : ℤ) ≤ d.natAbs := by positivity
  constructor
  · by_contra hh
    have hb : k < -((n : ℤ) + d.natAbs + 2) := by omega
    rw [min_eq_right (by omega)] at ho
    nlinarith
  · rcases le_or_gt k 0 with h | h
    · omega
    · rw [min_eq_left h.le] at ho
      omega

/-- The original doubly infinite family is formally summable at zero. -/
private noncomputable def family (n : ℕ) (hn : 0 < n) : SummableFamily ℤ ℚ ℤ where
  toFun := summand n
  isPWO_iUnion_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    refine ⟨-((n : ℤ) + 1)^2, ?_⟩
    intro d hd
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
    exact summand_lower_bound n hn k d hk
  finite_co_support' := coefficient_finite n hn

/-- The formal Laurent series in the published definition. -/
private noncomputable def series (n : ℕ) (hn : 0 < n) : LaurentSeries ℚ := (family n hn).hsum

/-- The finite negative-power polynomial, written in the inverse variable. -/
private noncomputable def rowPolynomial (n : ℕ) : Polynomial ℤ :=
  -1 + ∑ j ∈ Finset.range n,
    Polynomial.X ^ (j + 1) * (1 - Polynomial.X ^ (j + 1)) ^ (n - (j + 1))

private theorem z_mul (a b : ℤ) : z a * z b = z (a + b) := by
  simp [z, single_mul_single]

private theorem negative_binomial (j : ℕ) :
    1 - z (-(j : ℤ)) = -z (-(j : ℤ)) * (1 - z j) := by
  have h : z (-(j : ℤ)) * z j = 1 := by rw [z_mul]; simp [z]
  calc
    1 - z (-(j : ℤ)) = z (-(j : ℤ)) * z j - z (-(j : ℤ)) := by rw [h]
    _ = _ := by ring

private theorem negative_boundary (n : ℕ) :
    summand n (-((n : ℤ) + 1)) = -(1 - z ((n : ℤ) + 1))⁻¹ := by
  rw [summand, show (n : ℤ) + (-((n : ℤ) + 1)) = -1 by ring]
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
    negative_binomial, zpow_neg_one, mul_inv_rev]
  have hz := z_ne_zero (-((n + 1 : ℕ) : ℤ))
  field_simp

private theorem inverse_constant (j : ℤ) (hj : 0 < j) :
    ((1 - z j)⁻¹).coeff 0 = 1 := by
  have hn := binomial_ne_zero j hj.ne'
  have ho : (1 - z j).order = 0 := by rw [binomial_order j hj.ne', min_eq_left hj.le]
  have h := coeff_mul_order_add_order (1 - z j) (1 - z j)⁻¹
  have hi : ((1 - z j)⁻¹).order = 0 := by rw [order_inv _ hn, ho, neg_zero]
  rw [mul_inv_cancel₀ hn, ho, hi] at h
  rw [leadingCoeff_eq, leadingCoeff_eq, ho, hi] at h
  simpa [z, hj.ne', Ne.symm hj.ne', coeff_one, coeff_single] using h.symm

private theorem boundary_coeff (n : ℕ) (m : ℕ) :
    (summand n (-((n : ℤ) + 1))).coeff (-(m : ℤ)) =
      if m = 0 then -1 else 0 := by
  rw [negative_boundary, coeff_neg]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, neg_zero, if_pos rfl]
    rw [inverse_constant ((n : ℤ) + 1) (by omega)]
    simp
  · rw [coeff_eq_zero_of_lt_order, neg_zero, if_neg hm]
    rw [order_inv _ (binomial_ne_zero _ (by omega)), binomial_order _ (by omega),
      min_eq_left (by omega), neg_zero]
    omega

private theorem negative_finite_term (n j : ℕ) (hj : j < n) :
    summand n (-((j + 1 : ℕ) : ℤ)) =
      (Polynomial.X ^ (j + 1) * (1 - Polynomial.X ^ (j + 1)) ^ (n - (j + 1)) :
        Polynomial ℤ).eval₂ (Int.castRingHom (LaurentSeries ℚ)) (z (-1)) := by
  have hz : z (-1) ^ (j + 1) = z (-((j + 1 : ℕ) : ℤ)) := by
    simp [z, single_pow, nsmul_eq_mul]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, hz]
  rw [summand, show (n : ℤ) + (-((j + 1 : ℕ) : ℤ)) = ((n - (j + 1) : ℕ) : ℤ) by omega,
    zpow_natCast]

private theorem coeff_polynomial (p : Polynomial ℤ) (m : ℕ) :
    (p.eval₂ (Int.castRingHom (LaurentSeries ℚ)) (z (-1))).coeff (-(m : ℤ)) =
      (p.coeff m : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, coeff_add, hp, hq]
  | monomial j a =>
    simp [Polynomial.eval₂_monomial, z, single_pow, nsmul_eq_mul,
      ← single_zero_intCast, single_mul_single, coeff_single, Polynomial.coeff_monomial,
      eq_comm]

/-- Every nonpositive coefficient of the original bilateral sum is the integer
coefficient of the finite inverse-variable polynomial. -/
private theorem series_coefficient (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (series n hn).coeff (-(m : ℤ)) = ((rowPolynomial n).coeff m : ℚ) := by
  classical
  let t := (Finset.range (n + 1)).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
  have hs : {k : ℤ | (summand n k).coeff (-(m : ℤ)) ≠ 0} ⊆ t := by
    intro k hk
    have hk0 : k ≠ 0 := by intro h; subst k; simp [summand_zero n hn] at hk
    have ho := order_le_of_coeff_ne_zero hk
    rw [summand_order n k hk0] at ho
    have hkneg : k < 0 := by
      by_contra hh
      rw [min_eq_left (by omega)] at ho
      omega
    have hkb : -((n : ℤ) + 1) ≤ k := by
      rw [min_eq_right hkneg.le] at ho
      nlinarith
    refine Finset.mem_image.mpr ⟨(-k - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  change (family n hn).hsum.coeff _ = _
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset hs]
  change (∑ k ∈ t, (summand n k).coeff (-(m : ℤ))) = _
  rw [Finset.sum_image]
  · rw [Finset.sum_range_succ]
    rw [show -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by omega, boundary_coeff]
    have ht : ∀ j ∈ Finset.range n,
        (summand n (-((j + 1 : ℕ) : ℤ))).coeff (-(m : ℤ)) =
          ((Polynomial.X ^ (j + 1) * (1 - Polynomial.X ^ (j + 1)) ^ (n - (j + 1)) :
            Polynomial ℤ).coeff m : ℚ) := by
      intro j hj
      rw [negative_finite_term n j (Finset.mem_range.mp hj), coeff_polynomial]
    rw [Finset.sum_congr rfl ht]
    simp [rowPolynomial, Polynomial.coeff_sum, Polynomial.coeff_neg,
      Polynomial.coeff_one, add_comm]
    split_ifs <;> norm_num
  · intro a ha b hb h
    simp only [neg_inj, Int.natCast_inj, Nat.add_right_cancel_iff] at h
    exact h

open Polynomial

private lemma coeff_one_sub_X_pow (m r : ℕ) :
    ((1 - X : ℤ[X]) ^ m).coeff r = (-1) ^ r * (m.choose r : ℤ) := by
  induction m generalizing r with
  | zero => rcases r with _ | r <;> simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub]
    rcases r with _ | r
    · simp [ih]
    · rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ']
      push_cast
      ring

private lemma coeff_term (h m k : ℕ) (hh : 0 < h) :
    (X ^ h * (1 - X ^ h : ℤ[X]) ^ m).coeff k =
      if h ∣ k ∧ 0 < k then (-1) ^ (k / h - 1) * (m.choose (k / h - 1) : ℤ) else 0 := by
  have hexp : (1 - X ^ h : ℤ[X]) ^ m = expand ℤ h ((1 - X) ^ m) := by
    simp [map_pow, map_sub, expand_X]
  rw [coeff_X_pow_mul', hexp]
  by_cases hk : h ≤ k
  · simp only [hk, ↓reduceIte]
    rw [coeff_expand hh]
    by_cases hd : h ∣ k ∧ 0 < k
    · obtain ⟨⟨q, rfl⟩, hpos⟩ := hd
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      have hsub : h * q - h = h * (q - 1) := by rw [Nat.mul_sub_one]
      have hdvd : h ∣ h * q - h := by rw [hsub]; exact dvd_mul_right h _
      simp only [hdvd, dvd_mul_right, hpos, and_self, ↓reduceIte]
      rw [hsub, Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh,
        coeff_one_sub_X_pow]
    · have hnd : ¬ h ∣ k - h := by
        intro hd'
        apply hd
        refine ⟨?_, by omega⟩
        have := Nat.dvd_add hd' (dvd_refl h)
        rwa [Nat.sub_add_cancel hk] at this
      simp only [hnd, hd, ↓reduceIte]
  · have hd : ¬ (h ∣ k ∧ 0 < k) := fun hd => hk (Nat.le_of_dvd hd.2 hd.1)
    simp only [hk, hd, ↓reduceIte]

private lemma row_coeff (n k : ℕ) (hk : 0 < k) :
    (rowPolynomial n).coeff k =
      ∑ h ∈ (Nat.divisors k).filter (· ≤ n),
        (-1) ^ (k / h - 1) * ((n - h).choose (k / h - 1) : ℤ) := by
  unfold rowPolynomial
  rw [Polynomial.coeff_add, finsetSum_coeff]
  have hc : (-1 : ℤ[X]).coeff k = 0 := by
    rw [Polynomial.coeff_neg, Polynomial.coeff_one]
    simp [show k ≠ 0 by omega]
  rw [hc, zero_add,
    Finset.sum_congr rfl (fun j _ => coeff_term (j + 1) (n - (j + 1)) k (by omega)),
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun h =>
      if h ∣ k ∧ 0 < k then (-1) ^ (k / h - 1) * ((n - h).choose (k / h - 1) : ℤ) else 0),
    ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext h
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, _⟩
    exact ⟨⟨hd, by omega⟩, by omega⟩
  · rintro ⟨⟨hd, _⟩, hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, by omega⟩, hd, hk⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hpos : 0 < n := by omega
  change (series n hpos).coeff (-4) = _
  have hgen : ∀ k : ℕ, 0 < k → (series n hpos).coeff (-(k : ℤ)) =
      ∑ h ∈ (Nat.divisors k).filter (· ≤ n),
        (-1 : ℚ) ^ (k / h - 1) * ((n - h).choose (k / h - 1) : ℚ) := by
    intro k hk
    rw [series_coefficient n hpos k, row_coeff n k hk]
    push_cast
    rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := hgen 4 (by norm_num)
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide,
    Finset.filter_true_of_mem (fun h hh => by simp at hh; omega),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at this
  push_cast at this
  rw [this]
  norm_num
  have s3 : ((m + 3).choose 3 : ℚ) * 3 = ((m : ℚ) + 3) * ((m + 2).choose 2 : ℚ) := by
    have hq : ((m + 2 + 1 : ℕ) : ℚ) * ((m + 2).choose 2 : ℚ) =
        ((m + 2 + 1).choose (2 + 1) : ℚ) * ((2 : ℕ) + 1 : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m + 2) 2
    push_cast at hq
    linarith
  have h2 : ((m + 2).choose 2 : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have h3 : ((m + 3).choose 3 : ℚ) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) / 6 := by
    rw [h2] at s3
    linarith
  rw [h3]
  ring
