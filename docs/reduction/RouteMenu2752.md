# Which proof bounds can move?

Keep the submission and the conclusion `images2752.Security` fixed.
This menu concerns sufficient estimates in the proof only. **No spend
is approved.** The most promising priced pair is to omit endpoint 20
and use the binary interior profile. At the direct low and tight 624
baselines the two changes together target **283,230 B** for 47 low μG
and three heavy ticks. Their separate source estimates precede pruning.
They cannot close the [24,600,952 B gap](ResidualMix2752.md) on their own.
Endpoint deletion is already part of the speed scenario.

## How much room?

Use the positive scale s = 5713/4002 = 197/138 and D = 2^20.
The following amounts are conditional, with decimals truncated downward.
Keep two balances, since the final bill theorem checks each separately.
The last column reports their sum after scaling to candidate μG. It is
not a pool that can all be spent on one component.

| Starting proof | Low room before scale | Heavy room before scale | Total scaled μG |
|---|---:|---:|---:|
| Direct joint price, tight 624 with split | 296 | 3.318490382 | 427.287989893 |
| Weakened Bands price, same heavy | 18.150044441 | 3.318490382 | 30.647111306 |
| [Speed package](GateVerdict2752.md), binary, D16 and H221 | 221.85 | 0.090299006 | 316.827818147 |

For [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
the necessary arithmetic premise is F + J + L ≤ 4711.5, allowing
0.123 extra on retained only. At F = 1136, J = 4271/2, L = 1144,
subtraction gives 296. With the other two fixed the respective maximum
conclusions are 1432.123 retained including fee, 2431.5 joint, or 1440
late. These maxima cannot be combined. Replacing J by 2530580843/D
leaves 19031701/D. Binary and D16 instead debit 47 and 27.15 against
direct. The Walk changes remain within F. Use the direct balance lemma
before weakening. The [fixed Bands wrapper](../../src/SecurityBands2752.lean)
does not accept a higher F or L. Keep the low cap 10375 and the paired
proof unchanged. The additional rounding allowance in
[PairedBudget](PairedBudget2752.md) already concerns that same bill.

For heavy use the [summed route](TradeRanks2752.md), leaving the paired
term fixed at 109·4002/4379. The integer tick ceiling is

    floor((713.58 − 109·4002/4379) D) = 643788026.

Tight 624 uses 5284316 + 388974387 + 9278169 + 236771465 = 640308337
ticks. Thus replacing the first contribution alone permits 392454076
ticks, with 3479689 ticks spare before replacement. Moving to 287 and
omitting 20 leaves 3428876 whole ticks. H221 in the speed package has
already used 643693341 and leaves just 94685. These are sharp ceilings
for the stated arithmetic implications by subtraction. They require
new summed estimates when the pointwise caps change. They give no
license to drop a hypothesis of `heavy_of_retained`.

## Purchasing decisions

Positive B means a projected saving. Choose one row per account below.
The prices are from [TradeRanks](TradeRanks2752.md), census 3.2.3.1,
3.2.4, 6.2.3 and 11.7.31, with LowBillROI2752 at d4db32c43.

| Proof change | Spend before scale | B | Obligation |
|---|---:|---:|---|
| First, omit 20 | 3/D | 268230 | Merge (13,33] in both rows and recheck the endpoint comparison |
| First, omit 13 instead | 36688/D | 265119 | Different bracket, dominated at these prices |
| First and middle, remove split | 1547711/D | 0 | Restore spill too, saves time only |
| Joint, strict binary | 47 | 15000 | Simpler exclusion and changed handoff, exceeds Bands spare |
| Joint, 27 removals | 1008500/D | −4096 | Recheck affected cases and ceilings, costs source |
| Retained, pooled Walk R and P | 0.924123373 inside F | −120000 | R adds 95000 B, P adds 25000 B and requires R |

No positive source credit for a coarser case split follows from the time
estimate alone. The 27 removals and binary change have no disjointness
proof. Neither do independent endpoint omissions. The byte prices apply
to the route including its tables, not just the hand bucket.

## The ten families

The [source classifier](ProofBudget2752.md) groups by spelling. A family
can serve many roots. Below are concrete interfaces in the pinned source,
with the relevant downstream constraint. Zero means no priced deletion
from relaxing that interface. No one theorem represents the entire family.

| Family and existing B | Witness and conclusion | Relaxation at that interface |
|---|---|---|
| SignLog 5285625 | SignLogCapNondraw2752, capReached_of_rootModel gives CapReached for the reached prefix | Exact reader obligation. 0 μG, 0 B |
| FinalP 1600167 | Uniform2752FinalPProductRankSlicesAll, RankCert.fullSlicesHold proves FullSlicesHold | Required rank slices. 0 μG, 0 B. Try the [shared proof](ProofHeaders2752.md) independently |
| OrdinaryHistory 1038201 | Uniform2754OrdinaryHistoryProbePickBandsCohorts, rootClaim converts a Certificate into RootClaim at the same q | No uniform fee here. Need weights of every use before changing q. 0 μG, 0 B |
| LargeFirst 908358 | Uniform2752LargeFirstProduct, raw_eq identifies the sum of raw runs with the mass-weighted miss sum | Keep identity. Change the first-date aggregate downstream as priced above |
| ChainRepair 896124 | Uniform2754ChainRepairPhysicalReduction, filteredPrice bounds piece by unitCap times the mean filtered price for j below 44 and eligible m | No scalar slack per use. Changing the filter requires new weighted totals. 0 μG, 0 B |
| ChainRadius 801584 | Uniform2754ChainRadiusProofJointSparse, numericUpper dominates coldWeights by the numeric table for loads 3 through 28 | Use the retained ceiling only after summation. Walk alternative above costs bytes |
| Top2752 782058 | Top2752RecoveryDedup, bDedup_prefix_indep proves equal queries, node count and mapped output under suffix agreement | Structural equality. 0 μG, 0 B |
| HighSource 700340 | Uniform2754HighSourceTurnExact, turnExact gives half the exposed probability for t below 46 | Exact equality. Dropping the turn test doubles the local upper bound. 0 μG, 0 B credited |
| TransportBottom 615854 | Uniform2754TransportBottomDriverOuterServiceAddress, reassemble equates the two cardinality-weighted sums under stability | Arbitrary rational f. Taking f and −f forces equality even for a universal one-sided version. 0 μG, 0 B |
| InteriorBand 571148 | Uniform2752InteriorBandTransport, transport_le_fast bounds transport by fast for certified rows | Keep the lemma. Change joint price to 2182.5 for binary, within 2431.5 |

For example, replacing a half-mass estimate by the whole mass on a
nonnegative disjoint subinvoice of old cost x requires x more in that
same account. Doubling the entire late ceiling 1144 would demand 2288,
above 1440. Even attributing the full low margin to a subset only covers
x ≤ 296 at direct prices. This is a screening inequality, not evidence
that all late terms use turnExact. Likewise any universal additive
relaxation of reassemble for unbounded f gives equality by applying it
to both signs and all positive integer multiples. A shorter route must
specialize the consumer first.

Replay the arithmetic with
`python3 -I -B docs/reduction/scripts/RouteMenu2752.py`.
The estimates assume all other premises of each selected certificate.
Neither a new kernel proof nor measured package savings are claimed.
