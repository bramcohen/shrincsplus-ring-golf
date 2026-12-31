# Share the Product suffix across widths

Trade PW costs 0 μG. For each q from 12 through 25 compute and
prove the guard and blocks 10 down through 5 just once. Also
reuse the contractions entering block 4. Keep two distinct
block 4 offer calculations. Keep both cells for blocks 3 to 0
and both scalar readouts. This is independent of the choice of
internal packing radix. It needs identical radius lookups, not
a comparison between two different prices.

## Exact interface

In Uniform2754.ChainDetailed.Product.CellCommon at 3390f1aff
use its existing opens.

```lean
theorem suffixOffers (q u v j : ℕ) (hj : 5 ≤ j)
    (a b : ℕ → ℕ → ℕ → ℕ) (he : a j = b j)
    (f g : ℕ → List (ℕ × ℕ × ℕ)) (s : Mix.State) :
    rawOffers q u a f j s = rawOffers q v b g j s

theorem suffixCheck (q u v capN j : ℕ) (hj : 5 ≤ j)
    (a b : ℕ → ℕ → ℕ → ℕ) (he : a j = b j)
    (f g : ℕ → List (ℕ × ℕ × ℕ))
    (sb : NatBank) (eb : EdgeBank) (ones mask : ℕ)
    (cur next : PairBank) :
    checkStepAt q u capN a f sb eb ones mask j cur next =
      checkStepAt q v capN b g sb eb ones mask j cur next
```

For suffixOffers, alphaOf u j and alphaOf v j are both (1,1)
by eliminating j = 0, j ≤ 2, j = 3 and j = 4. Thus selectionNum
coincides including the denominator. In rawOffers each radius
read has the form a j k m. Rewrite by he. The only use of f
or g is under j = 3, a false branch. After these rewrites the
two folds agree as expressions, including the exceptional role,
all ceilings, order, duplicate terms and the final reversal.
There is no need to compare terms as sets.

For suffixCheck, shapeOf agrees even for j ≥ 2. Apply function
extensionality at the rank. The support test does not involve
width. Unfold stepAcc. Rewrite rawOffers at the decoded state
using suffixOffers, and rewrite shapeOf. All expressions now
agree, including the metadata tests. Congruence under checkRange
transports the whole block. The reader of a shared step needs
equality of the actual state and edge banks, not merely equal
dimensions. Use one bank for both as in PB.

## Construction

For the paired q use the common guard at stage 11. Its arrivals,
denominator, price bank and support depend on q and the state
alone. At a stage j from 10 down to 5 assume a single successor
bank. Compute the width 16 current bank and use this same term
at width 32. Transport the step proof by suffixCheck. The
well-formedness and monotonicity proofs refer to the same words
and support and transfer directly. In this construction there
is no need to show two independently generated bank constants
definitionally equal.

Check the finite condition on a j and b j before using this
construction. For the original rad functions, if k > 8 or
m ≥ 32 both return zero. For the other indices require both
radBank.get addresses (9j + k)32 + m to give their rawRad
entries. The equality of all those raw entries for j from 4
through 10 follows in the replay from comparison of the full
sparse dictionaries, including keys. In Lean use one common
tail definition with equality to each required lookup, or a
checked comparison on the 7 · 9 · 32 indices for each q.
A revised radius generator must reestablish this property.
No part of the induction needs quota equality.

For j = 4 the successor banks coincide, and shapeOf is 4 for
both widths. Hence at any fixed contract address the successor
reads, edge group and shift convolution agree. Store the
contract once and look it up by the full address in both offer
loops. Validate every hit and compute any missing address from
the shared successor. Do not transport the whole step at 4.
For example alphaOf 16 4 = (481,480) and alphaOf 32 4 =
(993,992). At n = 1 and w = 0 the selection polynomials already
differ. Keep each actual quota and all metadata in earlier
blocks. The argument does not identify prices across widths.

## Schedule and replay

Use ReaderStride2752 at 11712f7af to produce stride.py, then run

```sh
python3 -I -B docs/reduction/scripts/ReaderWidth2752.py < "$scratch/stride.py" > "$scratch/width.py"
python3 -I -B "$scratch/width.py" "$rows"
```

Use one width 16 batch for the five singletons 9,10,11,26,27.
For each of 12 through 18 and 19 through 25 first do the
width 16 batch, retaining the block 4 contract outputs by
address. Then do the width 32 batch from block 4 down, using
the same order of q. Require a cache hit at every block 4
request. Discard the cache after each paired batch. Thus
there are three batches at each of six late steps instead of
five, three sets of contractions at stage 4, and five full
batches at earlier steps. Guard evaluations were already
shared in PB and receive no additional credit.

## Replay result and timing sensitivity

All 33 cell comparisons to the pinned 84-row report and all
33 independent rational targets pass. All 4200 requests for
stage 4 contracts on width 32 hit the saved addresses. Output
SHA256 with LF is
`f146a118acd11887eecc14965339a18d203a279c431d123c3f5c6436ec6f01f9`.
The totals are 28079.496725589, 9623.986783155 and 7034.283003746
μG for mean, fee and fixed diagonal. One run used 77.10 Python
CPU s versus 108.27 for RS alone. No Lean timing is implied.

|Work|RS|RS with PW|
|---|---:|---:|
|Grouped contracts|109490|77246|
|Edges|1174140|822160|
|Shift contributions|8508907|5946689|
|Offers|121539|89283|
|Merged weighted terms|1641508|1324128|
|Rows|376365|274809|
|Guard representatives|13566|13566|

Relative to the original PB budget use

    X = 8930.18 + 1914.59 + 0.20·17238.08 + 3000
        + 55749.16·(0.50 a·(65462/64080)·77246/844460
                    + 0.25·89283/376365
                    + 0.25 b·(62480/62208)·1324128/4572309)
    Y = X + (X − 8930.18 − 3000 − 9.55)/32.

Keep the original denominators since the physical task still
covers both widths. With this linear word-length adjustment
and the missing-cell correction the CPU estimates are

|a|b|RS|RS with PW|Incremental saving|
|---:|---:|---:|---:|---:|
|1.5|1|32994.79|29079.05|3915.74|
|2|1|34898.52|30422.15|4476.37|
|2|1.5|37489.80|32512.41|4977.39|
|3|1|38705.97|33108.33|5597.64|
|3|2|43888.53|37288.86|6599.67|

Use 0 μG, reserve another 16000 B for PW on top of RS and
Fuse, high integration risk. No savings credited for radius
source. The 4977.39 s central difference is a sensitivity
before added proof overhead, not a build result. Against
31178.9747575 CPU s of hypothetical room after LC18 at r = 0
the central figure still misses by 1333.44 s. The optimistic
case leaves 2099.92 s before omissions. Validate cache retention,
per-stage sharing and peak memory in the queue. Do not combine
this table with savings for a different stride scheme without
recomputing counts.
