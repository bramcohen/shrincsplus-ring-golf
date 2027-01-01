# Ordered menu compression on the planned NativeGroup route

Work in Ordered.Census in
[NativeGroup](../../src/Uniform2754ChainOrderedProofNativeGroup.lean).
For fixed tag, retain the exact release date and distance, and price
only the cheapest positive credit in each such group. This compression
works even for a signed observable f because peak includes zero.
The tariff form uses the exact date in the cutoff, ready and guard
tests. The countdown for Packet.cost alone cannot replace this date.

```lean
variable {K : Type} [DecidableEq K]
def sameOffer (j : ℕ) (tag : Paired.Status → K) (a : Offer) :=
  (tag a.1, atTime (j+1) a.1, a.2)
def cheap (j : ℕ) (tag : Paired.Status → K) :=
  (menuAt j).filter fun a =>
    ∀ b ∈ menuAt j, sameOffer j tag b = sameOffer j tag a → charge a ≤ charge b
def reducedPeak (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K)
    (r : K) (f : Rates → ℚ) :=
  let S : Finset ℚ := ((cheap j tag).filter fun a : Offer => tag a.1 = r).image
    (fun a : Offer => f (menuRate k j s m a) / charge a)
  (insert 0 S).max' (insert_nonempty ..)

theorem cheapest (j : ℕ) (tag : Paired.Status → K) (a : Offer)
    (ha : a ∈ menuAt j) :
    ∃ b ∈ cheap j tag, sameOffer j tag b = sameOffer j tag a ∧ charge b ≤ charge a
theorem peak_eq (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K)
    (r : K) (f : Rates → ℚ) (pos : ∀ a ∈ menuAt j, 0 < charge a) :
    peak k j s m tag r f = reducedPeak k j s m tag r f
theorem menu_pos (j : ℕ) (a : Offer) (ha : a ∈ menuAt j) : 0 < charge a
```

Choose b by exists_min_image on the menu filtered for a's key.
It contains a. Every candidate matching b also matches a by
transitivity, so b survives cheap. For menu_pos split the two
inserts and pull a release back through mem_image and mem_filter.
At pending and centered the credit is 1. Otherwise it is 1 or
the radius, which belongs to {1,2,4}.

The reduced maximum is bounded by the original by inclusion. For
the converse take a maximizing member using max'_mem. Zero or any
nonpositive term is bounded by the included zero. For a positive
term the numerator is positive by pos. Replace the offer by b from
cheapest. Its menuRate is identical by the last two fields of the
key and its tag still matches by the first field. The smaller positive
denominator can only increase the quotient. Use le_max' on this
member. Apply to all four peak calls in ceilingRates, including the
numerator and denominator of the last field. Extra bill 0 μG.

## Evaluating the compressed menu

The filter is a specification. For generation enumerate one release
date and distance at a time. Under coarse or at saturated age four
the marked radius four is always legal and costs 1. For unsaturated
grouped, premium 4 and premium 2 require marked radius 4 and 2
respectively, with distance bounded by radius. Premium 1 uses radius
1 for distance 1, unmarked radius 2 for distance 2 and unmarked
radius 4 otherwise. Omit the last case at slot zero, where an
unmarked radius 4 is illegal. These are the smallest possible credits
by the radius list. Ties in cheap have identical images. Pending and
centered remain separate. This is a local pricing quotient only.

[ChainPeak2752.py](scripts/ChainPeak2752.py) enumerates the menu and
checks the credit formula for b=floor(j/4). At dates 32 through 43,
6,012 offers become 2,820 distinct keys in either grouped mode and
1,872 in coarse. Over all 44 dates the counts are 12,892, 6,996
and 4,048. A single tariff evaluation per key can feed the four
maxima. No kernel credit is booked. The 44 lines give date, menu
size, unmerged, merged and coarse counts with SHA-256
`cb9e6357dbf8fd45ae6902ea425ccd2805590d2657359846b7ba3f0370b567d1`.
