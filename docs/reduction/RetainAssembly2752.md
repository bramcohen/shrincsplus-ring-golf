# Retain assembly at 2,752

Use the [26 ceilings](Uniform2754WorkerThreeGroupedPair2752.md#1-replacement-goals)
and [common rate comparison](RetainLateRates2752.md). The goal is the
retain input of [W and M](LeanRemaining2752.md#retain-joint-interior-and-late-bill).
The earlier direct and terminal estimates in that checklist are superseded
here by the paired estimate and a separate terminal hypothesis.

The integer ceilings total 1,016,573,717 millionths of a µG.
The remaining terminal allowance is 119,426,283 millionths. The proposed
117,578,906 leaves 1,847,377 millionths free, conditional on both bounds.

In `Tight.Bulk.Joint2752`, let `CommonPairRows` require the upper comparison
from `commonPairRow` to `pairCap` for loads 3 through 28. Compose each
with `zRow_le_commonPairRow`. At loads 1 and 2 the account rate vanishes
and both caps are zero. Exchange the width and load sums in `directPrice`
and distribute its scale to get exactly the sum of `zRow`. Sum the
comparisons and check the rational cap sum in the kernel.

Apply `retain_natural` at book unit 2^500 with that direct bound and an
independent bound on the actual natural deck. For any terminal amount T
with 1,016,573,717 / 10^6 + T ≤ 1136 the conclusion is the retain input
with the single fee 123/1000 added. The specialization uses the proposed
terminal amount. Neither the per-load comparison nor the terminal price
is certified by this addition.
