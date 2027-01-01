# Divisibility and interval certificates for Fusion

The table of reduced differences R in [FusionMoments](FusionMoments2752.md)
passes an independent necessary test for exact equality in all
159 positions. A certificate using this test still needs almost
the full precision. It gives no source or CPU credit.

## First discrepancy

Write P_n(X) = ∏_{k<n} (X−k) with P_0 = 1. For every integer X,
n! divides P_n(X). For X nonnegative this follows from the
binomial formula, including zero when X<n. For X negative the
quotient is (−1)^n choose(n−1−X,n) by reversing signs.

For a rectangular prefix of a table T, let F(T,c,h) be the sum
of T i j times the coefficient of X^i in P_c times the coefficient
of Y^j in P_h over i≤c and j≤h. If T is the integer moment table
M, this is a signed sum of P_c(U) P_h(V) over its contributions.
Thus c! h! divides it. For R the script checks the same divisibility
directly, generating each polynomial by multiplication by X−k.

Here is the first discrepancy lemma in Lean terms, where the
parameters p and q can be the coefficients of any two monic
polynomials of the indicated degrees. Open Finset.

~~~lean
theorem firstDiff (M R : ℕ → ℕ → ℤ) (p q : ℕ → ℤ) (c h : ℕ)
    (hp : p c = 1) (hq : q h = 1)
    (prev : ∀ i ≤ c, ∀ j ≤ h, i+j < c+h → M i j = R i j)
    (div : ((c.factorial * h.factorial : ℕ) : ℤ) ∣
      ∑ i ∈ range (c+1), ∑ j ∈ range (h+1), p i * q j * (M i j - R i j)) :
    ((c.factorial * h.factorial : ℕ) : ℤ) ∣ M c h - R c h
~~~

All terms except (c,h) vanish by prev. At that corner monicity
makes the coefficient one. Apply with div obtained by subtraction.
Induct on c+h. To force equality it suffices to put both entries
in the same interval of width strictly below c! h!, since the
only possible multiple in the open difference interval is zero.
Strictness matters, as the endpoints 0 and c! h! demonstrate.
This proof requires the signed entries in the earlier rectangle.
Matching only their positive parts does not supply prev.

## A bound requiring no candidate arithmetic

Use K = 32400 and G = 1020 K². Put
W = 255 · 4 · 16 · (32^4 · 2025)^2. Then

    |M c h| ≤ B(c,h) = W G^c (332 G)^h.

Here are the constants from RimArithmeticDefSlot, DefRank and Guard.

* The absolute guard weights sum to 255 · 4 · 16. Each of the
  two path expansions has 32 choices per slot including signs,
  and the word weights sum to 2025. The triangle inequality
  gives W even if contributions cancel.
* Guard U is between zero and L=1020, and V is at most 5L
  since positions has at most five entries and each rank has
  four turn pairs. A length m suffix has depart at most 2^m−1
  by induction. Consequently a ≤ 15 · 2025 and b ≤ 2025,
  so each update preserves 0 ≤ U ≤ L at the new scale.
* At slot index i from 0 to 3 the first summand of x is at
  most 8 · 2025 + 16200 = K. The second is at most
  16200 + 2^i (2^(3−i)−1) · 2025 ≤ K. Also
  y ≤ (1+2+4+8) · 2025 ≤ K. The contribution
  (L x + y U)/(LK) is therefore between 0 and 9.
* In a depth-two tree the four leaves have cost at most 6
  each and initial reaches at most 1. Each join increases
  maximum reach by at most one. The three join charges are
  each at most 3. The outgoing cut starts from zero or
  another such tree and keeps both coordinates at most 3,
  since one is decremented and one replaced. The extra slot
  charge is at most 3. Thus 0 ≤ d ≤ 4(24+9+3) = 144.
  The late update has |56−d| ≤ 88 and the early update
  has |−77−d| ≤ 221. The normalized absolute V bound
  progresses from 5 to 88+5+9 = 102 to 221+102+9 = 332.

These bounds apply to the unmerged expansion and imply the
claim by summing absolute values. The generator checks |R| ≤ B
separately. No comparison with the actual moments is assumed.

## Precision test

Write c! h! = 2^e o with o odd. Suppose equality modulo 2^b
can be proved for this cell and b≥e. The first discrepancy
lemma makes the difference divisible by 2^b o since o is odd.
Choose b with 2^b o > 2B. This forces equality. Compare
against the smallest b with 2^b > 2B. Summing the individual
bit widths gives 121773 versus 125910, saving 4137 bits across
159 tests. These are arithmetic widths before any proof code.
Each residue computation remains an obligation. For instance
at (5,23) the candidate has 1274 magnitude bits and 5!23!
has only 82 bits. The argument does not justify a low precision
substitute for the matching proof.

Run [FusionIntervals2752.py](scripts/FusionIntervals2752.py)
under python3 -I -B with the same pinned source as FusionMoments.
