# Ranked cuts after the planned replacements

**The priced routes do not close the gap.** At 1c37db3f2 the
conditional FullScope gap is 41110111 B. Even with every proposal
below it remains 27555974 B before any unpriced integration code.
The earlier gap of 36576075 B would leave 23021938 B on the same
sensitivity. These are optimistic scenarios. No change to the
central estimate is booked.

[PrivateReach2752](PrivateReach2752.md) is a prerequisite. Wiring
the smaller M1, high and store suppliers is necessary to justify
the starting graph. It provides no further credit against it.
The 28313352 public layout B in that snapshot belong to a
different closure. Give the new minifier zero incremental credit
until a recount on the replacement graph subtracts the existing
public discount and prices stubs and imports. Never add the
public pruning percentage to an already pruned file.

## Ranked implementation plan

These are proposed implementers for primary to schedule. All
routes preserve the existing bounds. Require a checked consumer
and remeasure peak memory. No credit for an absent incoming edge
to an evidence root.

| Order | Edit and owner | Conditional B saved against forecast | Risk and first test |
|---|---|---:|---|
| 1 | W17.BP2 positions in 34 BinsData modules, W17 | 4556883 | High, BinsData4 and main consumer versus BF |
| 2 | W17.SSC short streams and sets, W17 | 3044956 | High, keep the extra profile at 3100 |
| 3 | W17.CS column slots, W17 | 2420572 | High, preserve the original sieve trees and checks |
| 4 | W19.20 and .22 retained arithmetic trees, W19 | 1210150 | High, cross-tree sharing under bounded memory |
| 5 | W19.19 then W21.105 sparse main and extra plus three-walk blocks, W19 and W21 | 1050000 | High, grouped check at rate 66 |
| 6 | W23.DR independent donor rows, W23 design and W20 transcription | 460139 | Medium, one endpoint through specOk |
| 7 | W21.103 ColGroups pages, W21 | 340000 | High, retain SSC wrapper |
| 8 | W19.21 regenerated RankPacking, W19 | 181438 | Medium, retain 64 profile checks |
| 9 | W21.107 shared masks after BP2, W21 | 170000 | High, crowded bin page |
| 10 | W21.106 menu pages, W21 | 120000 | High, keep both dispatch trees |
| 11 | Remaining minifier work, primary | 0 | Recount pending on integrated replacements |

The three transport rows round individually to one byte more
than their aggregate. Use the aggregate below. These are source
estimates, not measured builds. W17.BF saves 1421542 B in place
of BP2 if recomputation is too expensive. In that branch remove
the 170000 B mask credit too.

## FrontBound

The 155 exclusive names at 3ebc95883 have 16986704 B after
guarded pruning, including the direct 33661 B root. SSC, CS
and BP2 save 10022411 B together and leave 6964293 B before
integration. See FrontPayload2752 at b633c6274 and ColumnSlots2752
at fd544f2c9. The additional 1680000 B scenario changes main
and extra witnesses, group expressions, menus and the BP2
directory. These edits affect separate data or are priced
incrementally after the parent replacement.

[FrontMass2752](FrontMass2752.md) and [FrontCap2752](FrontCap2752.md)
are alternative proofs removing width-zero evaluations. Neither
makes the sieve or its bins disappear. Use FM for 288 bits if
the bound is accepted, otherwise FC at 320. Retain the 38
nontriple pairs with seven comparisons each and the triple
supplier. Price the bridge and the proof code on integration.
No direct byte credit for FM, FC or parallel rounding.

## Transport and the planned discount

At 1b6c24256 RetainedTransportCheck.specOk needs both
Recorded.price via rates and Raw.tariff and the actual donor
through fastBill and wireRow. The three modules total 7517490
layout B, outside the 160 guarded modules. FullScope charges the
other support modules at 341/467. Apply that factor to the old
three as a group, then charge the entire replacement. This is
more conservative than discounting the smaller replacement too.

| Supplier | Layout B | Raw saving estimate | Remaining B |
|---|---:|---:|---:|
| RetainedArithmetic | 5447777 | 2680000 | 2767777 |
| RetainedRankPacking | 624751 | 350000 | 274751 |
| RetainedDonor | 1444962 | 850000 | 594962 |

The forecast charges 5489216 B before replacement, leaving
3637490 B to pay afterwards, a net saving of 1851726 B.
Adding only this and the first three cuts leaves a gap of
29235974 B. The 14 trees and 14 box declarations match
RetainedArithmeticData at b24ab5a60 byte for byte. RankPacking
is the identical blob. This permits using ReaderLawBox2752
at b0183a456, ReaderLawReuse2752 at a502a9551 and
ReaderRankProfiles2752 at 593f0b286, once each. Keep all
arithmetic and tariff checks.

## W23.DR donor encoding

Retain all 648 literals' positions in the nine donorRow
functions. Replace each literal by the natural decoded from
one independent payload. For t from 0 to 359 let x be digit
t in radix 2^26. Predict from digit t−10, taking zero for
t < 10. For signed difference d encode 2d when d ≥ 0 and
−2d−1 otherwise. Write its base-128 digits least significant
first, setting the top bit of each byte except the last.
Pad each row with zero bytes up to a multiple of four and
use the same base85 alphabet as ReaderFrontPayload2752.

Decode 360 differences using at most four bytes apiece since
each code is below 2^27. Invert even z by z/2 and odd z by
−(z+1)/2 in integers. Add to the predicted digit before
converting to Nat and check the result in [0,2^26).
Induction on t proves the decoded prefix equals the low 26t
bits of the original. The prediction uses only the preceding
prefix. The new summand starts at bit 26t and fits exactly
one field. At t=360 check the source has no higher bits.
This proves equality of the entire word, even for out-of-range
queries. Keeping the outer functions and shift unchanged gives
the following extensional interface in the Recorded namespace,
where donorRowD is the decoded dispatcher.

~~~lean
theorem donor_eq_of_rows (donorRowD : Nat → Nat → Bool → Nat)
    (ok : ∀ e j b, donorRowD e j b = donorRow e j b)
    (e j : Nat) (b : Bool) (s i : Nat) :
    (donorRowD e j b >>> (26 * (10*s+i))) % 2^26 = donor e j b
~~~

Rewrite by ok and unfold donor. Reify the integers once at
elaboration. The integration test must check specOk on the
actual new data and all downstream users, independently of
this offline equivalence. Do not keep both copies in production.

The old hex strings occupy 1431306 B. Payloads total 519710 B,
largest 1230 B. Reserve 61596 B for wrappers and decoder, giving
850000 B net before the forecast overlap. No CPU credit.
SHA-256 in source order over base85 strings with LF is
`c50b4aaa3c87a7468251f183666e4e62fcccf577c00ace4cd616fe6150018b54`.

Run scripts/SizeRoutes2752.py with python3 -I -B on the FullScope
directory including front.tsv, cuts, new and src. Save the
original RetainedArithmeticData source from b24ab5a60 as arith19.
The script verifies the frozen identities, restores every row,
checks the shared trees and profiles, and prices the scenarios.
