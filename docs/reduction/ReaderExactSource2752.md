# Exact source handoff before rounding

Transcribe InteriorExactSource2752 at
c13cf6df311bbbe6255160c66a6711c4f14681b7 above f720aabba.
Checked.exact_bound gives the same amount comparison as the first
step of Checked.value_bound, with inputs.exactValue on the right.
Keep the fiber sum and the one-date division. Its positive factor
and the positive normalization denominator allow the identical
rearrangement. This gives scaled_exact. The physical-date proof
uses the same nonnegative weights, the supplied first date and
scaled_other everywhere else, giving schedule_exact.

Put the original SourceCheck fields through other into ExactSource.
For each supported trace take the supplied alphabet, instances and
quote, then use sourceSlices with the original offset witness type.
For unsupported traces use inactive. Full payment now gives
ExactSource.bound with no rounded receipt. The old SourceCheck
extends this data by recur and eval. Each old bound follows by
Inputs.rounded, division by the same positive normalization and
multiplication by the positive rate. None of the physical hypotheses
is removed. This step supplies no common prefix estimate.
