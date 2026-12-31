# Two direct buys

The reference is the direct price of 1016.573717 μG in
[LowBillTrades](LowBillTrades2752.md). Either option replaces
the direct input of [RetainSharedBudget](RetainSharedBudget2752.md).
Use the buy F when also collecting the retained subtotal slack.
Without F subtract the direct saving from 1136, by weakening
the sum of the actual charges. Include the 0.123 once outside F.
Keep the Walk inputs unchanged or apply their own change once.
At any load using either buy exclude D on that load. Do not
combine the two buys without a joint replay.

## One ceiling

Take the N(q) of [DirectGroupedReplay](DirectGroupedReplay2752.md).
By [DirectGroupedTransfer](DirectGroupedTransfer2752.md), for each
q=3 through 28 the paid rational row is at most N(q)/2^512.
Summing before rounding gives the following replacement for
the sum of D divided by a million.

    ceil(10^9 · sum N(q) / 2^512) / 10^9 = 1016.573701572.

To reproduce, use the 26 lines verified by DirectGroupedLimits2752,
digest `010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3`.
Read the third column in base 16, sum, multiply by a billion,
add 2^512−1 and shift right by 512. The buy is 0.000015428 μG.
Even a 2048 byte, one second allowance for replacing the final
sum comparison looks unattractive at this scale.

## One additional fine front count

In the pair route at 275c88ebb use the predicate

    coarse K j b := 6 ≤ K ∨ 6 ≤ j+b

in pairRear, pairRearC, the PairPrices evaluator and the corresponding
SourceRearMasks, SourceMaskPrice, SourcePackedCost, SourceReduced
and SourceFused branches. Preserve all cutoffs on activation counts.
This defines a new target. In particular, an improvement over the
old grouped upper need not dominate the old zeroNat.

For pairRear_bound the fine branch is reflexivity. The coarse
branch bounds the empty rear by its own maximum and each other
rear by the maximum on nonempty masks. It uses first membership
and nonnegative charges only. For pairRear_le_C the fine case
again has identical sides. The two coarse comparisons use j+b≤q,
which still follows from j≤K and K+b≤q, independently of the
choice of branch. The subsequent sums against nonnegative peaks
and multiplicities preserve both comparisons. This gives the
same lower physical side of the pair route. In pairRearC_le_P
use Prices.Valid's third field for every rear in the new fine
case. Its quantifier covers every K. The coarse case still uses
the first two fields.

On the changed cells K=5, h=j+b<6 keep all fifteen first masks
through the ceiling on the left weight, and use the actual rear
mask for each of the sixteen lanes. In particular rear_id needs
no new isolated indices. The front polynomials are already defined
at K=5 for every mask. Pool by equal cardinality in the high
region as for K<5. The antidiagonal proof in DirectGroupedTransfer
uses D≤p≤q−K and h<6 for the fine keys, with no smaller bound on K.
Thus the raw fee identity applies to these cells. The expanded
contraction uses the same 15 by 16 bound, the same scalar size
tests on the newly formed digits and the same 512-bit packing.
Do not infer the change by commuting a maximum with a ceiling.
There is no such step in the comparison with the physical sum.

## Cost of the additional count

In DirectFoldCost2752.py change only fine to k<6 and h<6.
This adds the K=5 cases with j+b≤5 and no others. With the
same two-version allowance the new count is

    11729335 + 2483258 + 1344848 + 209833 = 15767274.

Relative to 14246888 this adds 1520386 product sites per pass,
or 112.508564 seconds at 37 μs twice. Budget another 4096 B
for the predicate and target changes, assuming replacement of
the old evaluator in place. The estimate omits the changed fee
table preparation and needs remeasurement with the chosen proof.

## A self-financing time saving

Use the finer choice only at load 17. In the predicate defining
coarse use threshold 6 when q=17 and threshold 5 otherwise.
Replay by

    python3 -I -B docs/reduction/scripts/DirectFineFront2752.py

The [driver](scripts/DirectFineFront2752.py) substitutes the two
branches in prepare and the corresponding tests in price_inputs,
left_rows, contract and dimensions. For the present calculation
use only the first 15 lines including LF, SHA256
`9a16d5446d68655a5c72216d9867cf445448bb12f333f0ddd9c87cccc4f251e0`.
Its q=17 ceiling is 68633590 in millionths of a μG, buying
42591 millionths relative to 68676181. At this load alone the
two-version count in DirectFoldCost changes from

    258720 + 60354 + 26334 + 5040 = 350448
    295456 + 75474 + 26334 + 4802 = 402066

so this buy costs an estimated 3.819732 seconds and 4096 B.

Use [DirectOpenSweep](DirectOpenSweep2752.md) D everywhere else.
The q=17 open ceiling was 68676647. Thus the full charge becomes

    1016601808 − 68676647 + 68633590 = 1016558751.

The price improves by **0.014966 μG** over the installed sum.
Only that load needs the original prefix. Relative to D give back
the product savings of q=17, namely 5616 per projected stage and
flag, from summing n·(1+[x>0]) over x+c≤17 and 6≤n≤c.
This gives (283983−5616)·8·74 μs = 164.793264 seconds saved.
After paying for the refined terminal this is **160.973532 seconds
saved at +24096 B** in the two-pass model. This replaces both D
and the q=17 refinement. All per-load comparisons use their own
book and predicate. No additivity of errors within a load is
assumed. With E and M from LowBillROI on existing shared banks
the modeled net becomes −946465 B and −148.007332 s at the same
improved price. No new claim about source compilation or RAM follows.
