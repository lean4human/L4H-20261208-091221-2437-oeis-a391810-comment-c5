import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable

/-- The coefficient of (x^{-k}) in the bilateral Laurent series at zero.
For positive row indices, each coefficient has finite support in the summation index. -/
noncomputable def a391810Entry (n k : ℕ) : ℚ :=
  ∑ᶠ j : ℤ,
    let monomial : LaurentSeries ℚ := HahnSeries.single j 1
    (monomial * (1 - monomial) ^ ((n : ℤ) + j)).coeff (-(k : ℤ))

/-- OEIS A391810, COMMENT (C.5). Division is exact in `ℚ`. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    a391810Entry n 4 = -(((n : ℚ) - 3) * ((n : ℚ) ^ 2 - 3 * n + 8)) / 6
