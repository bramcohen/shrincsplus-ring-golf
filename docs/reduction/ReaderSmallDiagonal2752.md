# A scalar recurrence for all SmallV selection limbs

W19.26 applies to the selection step after raw rounding in
Uniform2754SmallBlock and the corresponding deriveWord step
at 315d20a4c. It can use either the original raw values or the
ones from W19.25. Let x be the original reversed row word of
length N+1, R its radix, and f(i) = limb R x (N−i). Define
operators on sequences by

    A f i = f i + 4 f (i+1)
    Q f i = q f i + p f (i+1).

## Statements for transcription

Use the following definitions inside Uniform2754.Small.Packed.

```lean
def mix (p q : ℕ) (f : ℕ → ℕ) (i : ℕ) := q*f i + p*f (i+1)

def cell (p q : ℕ) (f : ℕ → ℕ) (j w : ℕ) :=
  ((mix p q)^[j] (((mix 4 1)^[w]) f)) 0

theorem cell_next (p q : ℕ) (hp : p ≤ 4*q) (f : ℕ → ℕ) (j w : ℕ) :
    cell p q f (j+1) w =
      ((4*q-p)*cell p q f j w + p*cell p q f j (w+1)) / 4

theorem cell_limb (p q R M N x j w : ℕ) (hq : 0 < q)
    (bound : ∀ i ≤ N, limb R x i ≤ M) (hj : j+w ≤ N)
    (fit : 5^w*((p+q)^j*M) < R) :
    cell p q (fun i => limb R x (N-i)) j w =
      limb R ((1+4*R)^w*((q+p*R)^j*x)) N
```

## Proof

A and Q commute on all sequences. Expanding either order at i
gives q f(i) + (4q+p) f(i+1) + 4p f(i+2). Induct on j to
commute A through Q^j. Write g = Q^j A^w f. Then the numerator
in cell_next is (4q−p) g(0) + p (g(0)+4 g(1)), which is exactly
4 Qg(0) since p ≤ 4q. The division is exact even at p=0.

For cell_limb start with x and first multiply by q+pR a total
of j times, then by 1+4R a total of w times. After r multipliers
let C be M times the product of the first r coefficient sums.
Induct with two claims. Every limb up to N is at most C, and
for i+r ≤ N the limb at N−i equals the same r scalar updates
on f evaluated at i. Both are immediate at zero steps. For a
factor v+uR the next bound (v+u)C is below R by fit since all
remaining sums are positive. Apply Packed.digit after rewriting
limb as unpack by field. At index zero the shifted term is zero,
so the bound still holds. For i+r+1 ≤ N the index N−i is
positive, and its predecessor equals N−(i+1). Apply both
induction hypotheses to obtain exactly mix u v at i. Finally
take i=0 and commute A^w past Q^j. This proves cell_limb without
requiring a bound on the unobserved high part of x.

## Schedule

Start with f(0)..f(N), apply A to adjacent pairs, shrink by one
and record the first entry before every step including the last
singleton. The resulting vector is cell 0 w for 0 ≤ w ≤ N
with p,q,f fixed. Apply cell_next to every adjacent pair of the
vector for j to form the vector for j+1. Record the last element
of each vector. Reversing this list yields cell (N−w) w in
increasing w order. Use these numbers in the original check,
leaving all field comparisons, growth bounds, RHS factors,
ceilings and maxima intact. For the check implication obtain
bound and fit from its unchanged conjuncts before rewriting
the new inequalities with cell_limb. Require p ≤ 4q in the
new path, falling back to the old check otherwise. For SmallV
the given u values are ≥ 16, so all branches of num and den
have q positive and satisfy the guard.

## Pilot and cost

Run scripts/ReaderSmallDiagonal2752.py. Across the 588 word
calls at loads 1 through 28 it checked all 94374 selected limbs
against the original packed-power expression and verified all
divisions exact. The 660765 pure and 660765 mixed updates use
small multipliers on scalar values bounded by the row growth
checks. The generated words have the same SHA256 as W19.25,
83d32ad8189b1f37c327111c24b038369f40c3e78ef1c3d0fd32331521e95db1.

Allow +13000 B for proofs, schedule and calls at 0 μG. Take
zero CPU credit before measuring a queued pilot. More scalar
reductions may outweigh removing the large packed products.
Measure generation and kernel checking separately and retain
the original schedule if the new path is slower. Exclude other
replacements of the same selection step.
