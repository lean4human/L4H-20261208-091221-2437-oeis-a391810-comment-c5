# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s OEIS A391810 COMMENT (C.5) on the fourth negative Laurent coefficient

## Original statement

    For each integer $n\ge 1$, consider the formal Laurent series at zero
    $$
    S_n(x)=\sum_{j\in\mathbb Z}x^j(1-x^j)^{n+j},\qquad T(n,k)=[x^{-k}]S_n(x).
    $$
    where $k\ge 0$ and negative integer powers use inverses in $\mathbb Q((x))$. The outer sum is over all integers $j$. Each fixed coefficient has only finitely many nonzero contributions, and the least exponents of the nonzero summands are uniformly bounded below. The nonpositive coefficients are the integer coefficients of the polynomial $P_n(y)=-1+\sum_{h=1}^{n}y^h(1-y^h)^{n-h}$ in $y=x^{-1}$. The displayed row of the triangle runs from $k=0$ through $B_n=\left\lfloor\frac{n+1}{2}\right\rfloor^2$, with all coefficients for $k>B_n$ equal to zero.
    
    Does Hanna's COMMENT (C.5) hold for every integer $n\ge 4$?
    $$
    T(n,4)=-\frac{(n-3)(n^2-3n+8)}{6}.
    $$

## Source or original work

    Paul D. Hanna’s OEIS A391810, internal format revision 39, explicitly lists (C.5) among its conjectural formulas. Haobo Ma and Wenlin Zhang subsequently proved the full identity in Corollary 2 of their version 4 note. The fixed TrureTuring declaration divisor_formula states the same full-range identity in its final conjunct.

## Definitions and assumptions

    The row number is an integer $n\ge 4$. The index $j$ in the bilateral Laurent sum ranges over $\mathbb Z$. The selected coefficient has exponent $-4$, lies in the inclusive row range $0\le k\le B_n$, and retains its sign. Division by $6$ is exact in $\mathbb Q$.
