# Share the mixed differences across all marked row comparisons

W19.36 covers the 313 comparisons left by W19.35 in the
Alias29MEval family at 315d20a4c. For each b the coefficient
quickDiff b id depends on just four coordinates. A single
checked sparse table can serve all exponents and all marks.

## Table construction

Set n=cap b+1. Each alphabet entry supplies four digits dᵢ<n.
For each entry add signed units at the 16 points obtained by
choosing dᵢ or n in every coordinate. Use sign (−1)^t where
t is the number of n choices. Collect equal coordinates.

To justify this construction note that for 0≤xᵢ≤n the count
is the number of entries with dᵢ<xᵢ in every coordinate. For
a zero coordinate this follows from the explicit branch of
cnt. Otherwise the relevant packed position has four base-17
digits xᵢ−1. Each alphabet entry contributes at digit vector
d plus a shift in {0,…,8}⁴. These sums are at most 16 in
each coordinate, so equality of positions is componentwise.
There is exactly one such shift if all dᵢ<xᵢ and none
otherwise. The multiplicity is bounded by the alphabet size
at most 2025, below R=2^24, so the field does not carry.
The two shifts in chunk and cnt use 6936=24·17². Their
combined offset is the required position times 24 and the
second extraction is within the chunk since x,y≤9.

Extend the one-dimensional factor [d<x] by zero beyond n.
Its difference at x is [x=n]−[x=d]. The product of four
factors is precisely the contribution to amountAt b id,
including the outside guard. Each difference acts on only
its own factor, and differences commute with the finite sum.
Expanding the four factors gives the stated 16 contributions
because four is even. At any fixed point every contribution
has the same sign, determined by the positions equal to n.

## A short verification interface

For transcription one can avoid formalizing the packing
derivation a second time. Generate the table, then check it
once per b against quickDiff b id on the original grid.
Use markSum from ReaderMarkSupport2752. In Alias29.FastRows:

```lean
abbrev Point4 := ℕ × ℕ × ℕ × ℕ

def grid4 (b : ℕ) : Finset Point4 :=
  let g := Finset.range (cap b+2)
  g.product (g.product (g.product g))

def signed4 (b : ℕ) (t : Point4) : ℤ :=
  quickDiff b id t.1 t.2.1 t.2.2.1 t.2.2.2

theorem markSum_sparse (b : ℕ) (F : W4) (S : Finset Point4)
    (d : Point4 → ℤ) (sub : S ⊆ grid4 b)
    (ok : ∀ t ∈ grid4 b, signed4 b t = if t ∈ S then d t else 0) :
    markSum b F =
      ∑ t ∈ S, d t * (F t.1 t.2.1 t.2.2.1 t.2.2.2 : ℤ)
```

Convert total to range sums and remove mulTerm as in W19.35.
Use sum_product three times in reverse, rewrite by ok, and
restrict the sum to S by sub since the terms outside S are
zero. The checker can implement membership by a grid bitmap
with a separate signed value lookup. Avoid testing membership
by linear search through thousands of points at every cell.
Use one shared equality proof for each b. Generate the support
indices in order, and check their strict increase, range and
bitmap agreement to justify a list traversal of S.

For each (b,s,d) map the surviving points to the triple
(markC,markA,markB) at base. Group equal triples by summing
their signed coefficients. This preserves every result by
distributing the common product of powers over each fiber
sum. Discard zero coefficients. Skip a triple with a zero
component only if the corresponding exponent is positive.
Keep the grouping shared across all exponent choices. A first
pilot can use only the sparse table to avoid sorting proofs.

## Evidence and price

Run scripts/ReaderMarkSparse2752.py. It compares the 16-point
construction with direct successive differences of the prefix
counts on every grid point. It then evaluates the grouped
triples against all 582 original literals, including the 269
zeros. The support transcript SHA256 is
a59ce6edad6671791d5d79e10451c25920a642437ce04d61ee80208895611c6f.

| b | Grid | Support |
|---|---:|---:|
| 1 | 4096 | 1187 |
| 2 | 10000 | 2338 |
| 8 | 6561 | 1974 |

On the 313 residual comparisons, 2085472 dense visits become
557579 sparse visits, 463784 after grouping, and 275656
nonzero products after the exponent guard. Charge setup
separately, including the 20657 grid checks. Generate data
during elaboration with independent verification. Allow
+26000 B for source, proofs and application sites, 0 μG and
zero CPU credit pending timing and peak measurements. Risk
is high if table decoding or grouping consumes the savings.
No credit for W19.35 cases is included here.
