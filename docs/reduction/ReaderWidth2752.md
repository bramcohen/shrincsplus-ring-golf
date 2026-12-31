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
