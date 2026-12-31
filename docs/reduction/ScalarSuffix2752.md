# Share scalar continuations across the paired widths

For each q from 12 to 25 use the same continuation from block 5
onwards in both widths. This gives the radius equality required
by ReaderWidth2752 at 065cbb50c when using the rebuilt bank.
It also removes a second set of backward scalar evaluations.

## Data and price

At 6263f64d0 replace the width-32 valT tree by a call to the
width-16 valT when b ≥ 5, keeping the low five rows. Keep the
outer guard b < 12. Move the functions to table-only modules as
in [RadiusRebuild](RadiusRebuild2752.md). For b ≥ 12 both
original trees return zero. Within each row both return zero at
k > q. Alternatively define a total splice as below, taking its
second argument to be the extracted low-rows function.

Run `python3 -I -B docs/reduction/scripts/ScalarSuffix2752.py SRC626`.
The existing parser evaluates all guards independently in the
two original trees. All 1911 entries of rows 5 through 11 agree,
including zero entries. Row 4 differs for every q, so sharing
the current continuation one row earlier fails. The 109500 B
of hex constants are only part of the repeated source. Removing
the corresponding comparison trees and inserting the calls saves
282582 B before adapters, ignoring indentation savings on the
retained row 4. Digest of the concatenated revised fragments
b391ca0e56de737caab9cbdc73c24e825ac3daf27ec522d4a2196fb7e107a612.

For G1 spend 0 μG, save **145000 B incrementally**, credit 0 s.
Reserve ceil(40% of 282582) = 113033 B for the overlap with
SourceStructure row 7. Reserve the remaining 24549 B for wiring,
table visibility and transport lemmas. No savings from eliminating
check proofs are included. Medium proof and integration risk.
This is separate from Defs rawRad, Step and the grouping of paired
state banks. Reprice if row 7 replaces the tables themselves.

## Transport proof

Use the Product namespace of ScalarV2 with Small.Packed names
qualified. These are the interfaces. rawFromT is defined in
RadiusRebuild.

```lean
def spliceT (a low : ℕ → ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  if 5 ≤ b then a b else low b

theorem pairedBlock (L : Uniform2754.Small.Packed.Low)
    (q b : ℕ) (hb : 5 ≤ b) (a low : ℕ → ℕ → ℕ) :
    checkBlockStep L q 32 b (spliceT a low b) (spliceT a low (b+1)) =
    checkBlockStep L q 16 b (a b) (a (b+1))

theorem pairedRaw (L : Uniform2754.Small.Packed.Low)
    (q b : ℕ) (hb : 4 ≤ b) (a low : ℕ → ℕ → ℕ) :
    rawFromT L q 32 (spliceT a low) b = rawFromT L q 16 a b
```

For pairedBlock both splice branches select a. In Uniform2754SmallBank,
skip is zero for b ≥ 2, so shape and alphabet agree. For b ≥ 5
both num and den are 1. Unfold yInt and yCommonDen. Shape is their
only width-dependent input. By extensionality in m and idx the
integrand used in survivorTotals agrees, so its list agrees.
With equal p,d,N, weights and denominators, both arguments of the
natLeBool in checkRowStep agree for every w. The outer ranges are
identical, proving pairedBlock. The seed at 11 uses only the same
a 11 and q, so transport it directly. Retain independent checks
at 0 through 4 including the step from the low row 4 to a 5.

For pairedRaw use extensionality in k and m. The outside guards
coincide. In the inside branch shape agrees already at b ≥ 2
and the denominator fullDenom depends on width only through that
shape. The continuation read is at b+1 ≥ 5. Thus the two rounded
expressions coincide, even at b=4 where the selection probabilities
can differ. Convert raw to rad by the guarded bank lookup proof.
The two selectors return zero outside the addressable range, and
inside it the same lookup equality applies even outside the tested
triangle since both raw functions return zero there. At b ≥ 11
the selector guard fails. This establishes the function equality
needed for suffixOffers, with the distinct offers at b=4 retained.

Equality to the old constants is a replay check only. On the new
data the transport proof is parametric in a and low. It requires
the actual width-16 certificate, the width-32 low checks and the
existing scalar root and bank proofs. No hash substitutes for these.

SRC626 is the src directory at 6263f64d0.
