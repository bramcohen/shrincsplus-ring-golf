# Retain allowances for two interior trials at 2,752

At `7fa4c14516` assume the indicated trial total N in ticks **including
spill**. Apply [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean)
with the repriced per-band bounds, tick checks and total. Divide by
2^20 to take J = N/2^20. The original [BandBalance](BandBalance2752.md)
total alone cannot establish either smaller N.

At L = 1144 the exact maximum F is 3567.5 − N/2^20. Following
[RetainRoute](RetainRoute2752.md), subtract 103.713903664 for the
terminal bound and then 958.914184783 for the warm baseline to get
the allowed total Δ. The fee 0.123 is already outside F in the
retained inequality. All amounts below except ticks are in µG.
Round F **down** to whole billionths and use exact J throughout.
The last column assumes a prefix Δ through load 22 bounded by
104.048, solely to illustrate the remaining room for loads 23–28.

| Case | N | F | Direct cap | Total Δ allowed | After prefix |
|---|---:|---:|---:|---:|---:|
| Strict OR | 2,225,996,378 | 1444.624425888 | 1340.910522224 | 381.996337441 | 277.948337441 |
| Packed | 2,278,702,757 | 1394.359705924 | 1290.645802260 | 331.731617477 | 227.683617477 |
| Fixed Fold caps | 2,239,234,048 | 1432 | 1328.286096336 | 369.371911553 | 265.323911553 |

**Strict OR fits the original Fold split.** The limit 2135.5·2^20
leaves 13,237,670 ticks spare. Use
[security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean)
with F = 1432 and the third row's Δ allowance. Packed exceeds this
limit by 39,468,709 ticks. Its J is strictly between 2173.140 and
2173.141, so 2173.140 would understate the cost.

For either trial at its own F use
[hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean) directly
as in BandBalance §3. The [exact check](scripts/BandRebalance2752.py)
verifies only the allocation. The trial totals, full retained bound
and other security inputs still require their own proofs.
