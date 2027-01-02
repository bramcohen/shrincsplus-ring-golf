# Certificate probe table recovery

RT-02 remains open for generator provenance. The table below identifies
where a candidate output would be checked. A consumer that assumes a
premise leaves a gap until the premise has a proof.

## Measurement scope

At `g6m42/cert-asm` revision `e14a14b9617168f9055f850be9b8a6d0be7b5c2f`,
the missing-table report from `tools/build.py` for
`Uniform2752CertificateReduced` lists ten excluded imports. The counts
below are direct importing modules measured by that report. They sum to
32 import edges. The rows use the prefixes
`Uniform2754ChainRadiusProofJointShiftLight` (first six) and
`Uniform2754ChainWarmProof` (last four). Check names come from source
inspection. No kernel replay is claimed here.

| Missing suffix | Importers | Candidate source or input | Check to replay or obligation to discharge |
|---|---:|---|---|
| DueMenus | 10 | Historical Lean source A | DueOne and DuePair cases, DueJoin.allFrontDue and allRearDue, DueHigh.frontDueLe |
| FiveFlat | 7 | Historical Lean source B | FiveFlatLive2 through FiveFlatLive5 and the FiveFlatPend cases for flatLive5 and flatPend5 |
| FiveMenus | 1 | Historical Lean source C | FiveWords.frontPacked5 and rearPacked5 require allF5 and packedG5 evidence |
| Quote16 | 1 | Quote16S1 first step, replacement rows below | Complete the CountChecked steps and check PerWidth16.day0 through day7 and priced |
| Quote32 | 1 | Replacement rows below, original unknown | Check the width-specific fee transitions and PerWidth32.day0 through day7 and priced |
| Quote64 | 1 | Replacement rows below, original unknown | Check the width-specific fee transitions and PerWidth64.day0 through day7 and priced |
| Four | 5 | Replacement menu data below | FourEvens, FourOdds, FourOddsB and FourG4At2 check Front and Rear cases. MenuTrial.covered requires test evidence |
| FourCore | 2 | Replacement panel and ledger below | FourEndpoints.checkThin, initialCheck and billQ4, then FourPrice assembly |
| FourRates | 2 | Replacement rates below, original unknown | FourVerify0.rate0L0 through rate0L4 and FourRootRates rate families, then FourPrice |
| TraceRootRates | 2 | Regenerated digits below, matched TraceLight | TraceRootStage.laneRead and TraceUsable.usable. The latter requires Correct D |

## Recovered source identities

Measured with `git ls-tree -l` at
[the due-menus revision](https://github.com/bramcohen/shrincsplus-ring-golf/tree/7a03564af29e6cb62d7cad2626e4cb7b18e06fc7/src).
Each path is `src/` plus the expanded module name and `.lean`.

| Source | Bytes | Git blob |
|---|---:|---|
| A | 4320 | `18b386565ed0f7a0871ccf2e8e846deefc47ca49` |
| B | 19840 | `36667b1200895ac680044b4ba17cfcc075c9c38d` |
| C | 6133 | `9e4171f379bc47978a7fbfb2e086634c9a6b9662` |

The lengths match the probe inventory. Size alone cannot establish
identity with the excluded files. The historical imports include
`Uniform2754ChainWarmProofFourPrice`, which still depends on missing
inputs. Recovering these three files alone cannot close the probe.

## Generator search and remaining gaps

Searching the probe's generators by module name and distinctive output
identifiers found no verified emitter for any row. The nearby WarmProofRank
and WarmProofTraceTile scripts produce catalogue and book material.
They do not establish the origin of the missing rates.

For TraceRootRates, [WalkDigits2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/81e76727bda457521e4f7bb5fe4ad8073272a52c/docs/reduction/WalkDigits2752.md)
records a comparison with recovered copies. I measured the same 58 hex
words in TraceLight lines 5–65 at the probe pin. In source order, write
each as lowercase hex without a prefix or redundant leading zeros and
append LF after each word. SHA-256 of that stream is
`9ca89761777ca870d4092355509a2c9adb9e126a27be8f507ca9560da2d69d94`.
This identifies the input stream only. The full source, default case,
wrappers and proof dependencies still need verification.

For each row the remaining provenance evidence is the original generator
and invocation, or confirmation that the module was authored directly.
Compare regenerated output against an authenticated full file, then
rebuild the consumers and the certificate root with kernel checking on.

## Reconstructing the three quote counters

The search `git log --all --full-history --name-only --` on the ten exact
source paths found only A, B and C in the fetched history. A replacement
counter can instead be derived from the inequalities themselves.

**Approach.** Use the registered gather packets for the incoming line
costs. At each step select the smallest entry satisfying every obligation
in `CountChecked` for that step. Compare the first result at width 16
with the independent `Quote16S1` rows before using the later results.

**Estimate.** From `Ready3.useCounter` the required output is exactly
three widths times six transitions times two Boolean values times four
indices, or 144 natural numbers. The register has four relevant kinds
(one common kind for blocks 2 through 6 and one per width for block 1).
The ten pairs with e + l ≤ 3 therefore call for 40 packets. These are
counts derived from the definitions, with no CPU estimate implied.

**Argument.** Fix width u and begin with the seed of `useCounter`.
For step m from 0 through 5 set b = 6 − m. For each Boolean h and
index k from 0 through 3, enumerate x, y, z, ty, tz in that same range,
retaining exactly k + x + y + z ≤ 3, y = 0 implies ty = 0 and z = 0
implies tz = 0. Each family contains the all-zero choice. Evaluate
`countRun u b 3 F h` on each corresponding window with the unused
coordinate zero. Define G(h,k) to be their maximum. Every retained
value is bounded by G by definition. Conversely, a bound for every
retained value bounds the maximum. Thus G is pointwise least on these
indices for this F. Continue with F = G and set unused indices to zero.
This justifies the construction at the level of the definitions.
It still requires checking the actual generated numerals against Lean.

In the computation of `cachedLine`, the second flag is true, so
`markNext` accepts every tag. Sum the three 160-bit fields at offset
1120 k + 160 s. The other factor of `lineBill` comes from the digit of
`capCode` at e + 4 l in base `capBase`. Use the full palette formula,
including its tag-2 exception, even when the tag exceeds the count.
The seed and all six `CountChecked` obligations feed `useCounter`,
which supplies the `ready` interface needed by `PriceThree.allCounters`.
The separate daily bounds remain obligations for the three PerWidth
modules. These are proof gaps until checked.

### Replay of candidate rows

Run `python3 -IB docs/reduction/scripts/quote_counters_2752.py --out /tmp/quote-rows.txt`
from this checkout. The script uses the recovered
`generators/recovered/primaryStates/ed36/Uniform2754ChainFootprintPacketValues.py`
evaluator with the pinned literal alphabet on main. The evaluator's own
historical checkout loader is unnecessary here. The script pins the
alphabet input directly and checks the seed transition against
`Quote16S1.lean`. Each output line records width, step, Boolean as a bit,
index and a lowercase hexadecimal value without the prefix.

Measured by this replay, all eight available first-step values agree.
The complete candidate file has 144 lines and 19,146 bytes by `wc -lc`,
with SHA-256 `11a639a294d3d0c8ffbc73e7aa68b7352dd06f903d91560a7f2197c59192176f`.
The other 136 entries have no comparison against historical output.
This is a replacement data generator for Quote16, Quote32 and Quote64.
It does not recover their original emitters or certify the daily bounds.

## Rate reconstruction

**Approach.** Evaluate the empty-mask catalogue columns used in
`ChainRimAction.lanes` from the alphabet. Use the definitions of
`ChainRimBooks.shelf` and `WarmProof.majorant` to select and combine
the columns. Validate the root path against the tracked TraceLight words.

**Estimate.** The definition of FourPrice.laneId requires five cases,
represented by (width, catalogue block) = (16,7), (16,1), (32,1),
(64,1), (16,0). At each total q = l + n from 0 to 4 there are q + 1
choices of l and q + 1 choices of output j, giving exactly
5 × (1 + 4 + 9 + 16 + 25) = 275 rates. For root load l from 0 to 28,
the two flags require 2 × (1 + … + 29) = 870 limbs including zeros.

**Argument.** For each mask the six catalogue entries (a,c,d,e,g,h)
encode the polynomial
`(a+cX) + (d+eX)Y + (g+hX)Z`.
In its q-th power the coefficient of Y^(n−t) Z^t is the product
of the three linear factors in X raised respectively to l, n−t and t,
times the multinomial coefficient. Sum over alphabet words with
multiplicity, then use sign (−1)^popcount(mask) for inclusion-exclusion
at the empty mask. The multinomial coefficient is also in the positive
denominator of WarmProofRank.value, so it cancels before rounding.
For the false lane take the nonnegative part of catalogue zero.
For the true lane take the nonnegative part of catalogue two minus
catalogue zero and double the denominator. Apply upward rounding in
units of 2^−500 to each separately, zeroing the true lane when j = q.
Maximize their sum over 0 ≤ t ≤ n to obtain FourRates. At block zero
and n = 0 keep the lanes separate and pack each at stride 560 for
TraceRootRates. This is a data reconstruction argument. The equality
proofs in FourVerify0, FourRootRates and the root paid obligation still
need kernel replay.

### Rate replay

Run `python3 -IB docs/reduction/scripts/warm_rate_rows_2752.py` on main
with this change. Use `--out` with a new directory to retain the data.
The script implements the rank queries in
`generators/Uniform2754ChainRimHistGen.py` and the pricing calculation in
`generators/Uniform2754ChainWarmProofRank.py` directly in Python integers.
For the coefficient extraction, each unsigned row polynomial has sum
at most 620000 (checked during replay). Its powered coefficients are
bounded by 620000^28 < 2^560. Extract them before signed summation
to avoid borrowing between limbs.

Measured with this script and `wc -lc`, the TraceRootRates stream is
58 words and 60,021 bytes. Every word matched TraceLight, including
zero words. The FourRates stream is 275 rows and 24,692 bytes, with
SHA-256 `8ce77914f02c60796e00ae6e01915689799a4131e124046012459f37c4f00fae`.
Its fields are case, l, n, j and the hexadecimal numerator over 2^500.
Both byte counts describe replay data only. They cannot be used to
estimate a packed Lean module without accounting for its definitions,
checks and imports.

For a second calculation I used the original NumPy
`Uniform2754ChainRimHistGen.lanes` arrays grouped by identical row
with multiplicity as the histogram input to
`Uniform2754ChainWarmProofRank.value`. For each case above and each
(l,n,j), evaluate it at (q,early,late,mask) = (l+n,n−t,t,0) over
t = 0 through n. Sum the flags except for the suppressed true flag
at j = q and take the largest sum. Measured by integer comparison,
all 275 results agreed. Both methods share the pricing specification,
so agreement checks the transcription only.

## Load-four menus and ledger

**Approach.** Take coordinatewise maxima within each mask cardinality,
then apply the same finite sums as the consumers. The script uses
`Uniform2754WorkerThreeMenuRows` for the individual tickets. Agreement
with the Lean ticket functions remains an obligation.

**Estimate.** At load four, the front domain comprises 15 nonempty
masks and five counts. The rear domain comprises 16 masks at zero
and two additional limits for each of masks 4 and 8. The panel has
six (c,v) pairs with 0 ≤ v ≤ c ≤ 2, each at four front cardinalities.
Three widths times eight ledger stages times five live counts give
120 cutoffs before sharing.

**Argument.** Group front rows by (cardinality, degree, index) and
rear rows by (cardinality, spent, degree, index), including each
permitted count or limit. Round each positive maximum up to the next
power of two, retaining powers of two unchanged. Zeros stay zero.
Use the resulting bounds in FourCell.upperCell. Its two raiseTicket
multipliers cancel against the common denominator in FourCell.bound,
leaving a factor of 2^(42(a+e)+11s) in the denominator for degrees a
and e and spent count s. The sleeping fee is the binomial expansion
of repeated mixing with (1,8/2048). Compute each tail with exact
fractions, then bound the four first-mask sums by their maximum.
For each stage apply the nonnegative fallback sum to the preceding
cutoffs. The binomial weights in banded are the coefficients of
(1+4X)^t (1+2X)^(n−t), where t = min(n,2). Check the final rational
invoice using rootMix with the zero-live entry suppressed, as in the
load-three ledger. The charge and rounding claims still require the
Lean checks listed above.

The template for this calculation is the public load-three proof at
the probe pin. In a preliminary check, rounding front maxima up to
powers of two reproduced all 11 nonzero `Bulk.upF` values. The same
operation on rear maxima reproduced only 21 of the 32 nonzero
`Bulk.upG` values. All 11 mismatches were at s = 1 and precisely a
factor of 2048 below the stored value. The candidate generator therefore
multiplies the rear maxima by 2048^s before rounding. This increases
the bounds and reproduces all 32 load-three entries. It is a choice of
upper bound inferred from the reference data.

Round each panel entry, initial maximum and sweep cutoff upward to
multiples of 2^−360, matching the denominator of the load-three
tables. With the stored load-three front and rear values, I measured
agreement by rational comparison with all 12 panel entries and all
96 ledger entries in `Q3Panel` and `Q3Data` at the probe pin,
expanding shared cases and zero defaults. This cross-check tests the
recurrence independently of the replacement load-four menu data.

### Menu and ledger replay

Run `python3 -IB docs/reduction/scripts/warm_four_2752.py` in this
checkout. Use `--out` with a new directory for the four tables. To
repeat the load-three check, add `--reference` with the path to the
probe pin's `src` directory. The two sparse tables list nonzero
coordinates followed by the integer value, with zero elsewhere.
The panel uses (c,v,f) and the cutoff uses (width,stage,live).
Both end with an exact rational. The replay manifest records the
stream digests.

Measured by this replay, there are 26 nonzero front and 93 nonzero
rear entries, 24 panel values and 120 cutoffs. The ceiling of the
computed invoice multiplied by 10^9 is **37,353,308**. This leaves
one unit at that scale under the **37,353,309** target in
`FourEndpoints.billQ4`. The check uses exact fractions. The replay
provides candidate data for Four and FourCore. Kernel checks for
Front, Rear, panelChecks, initialCheck, allRolls and billQ4 remain
open, as does the identification of the original generators.
