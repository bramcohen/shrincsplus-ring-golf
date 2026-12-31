# Retry rate from the failure-log row inputs

## Approach

Use the logged stage addresses in the physical selection predicate.
On a selected digest, replay the earlier failed visit at the highest
shared address. Only stages in the fresh part of the visit can fail.
Use one painted-table first pass for each such stage.

## Estimate

The conditional retry probability is at most the sum of the four
stage shares for every selected digest. The physical filter can only
lower the original pick probability. This yields the constant
FreshRetry.ceiling 0 even with a nonempty history, since no reused
place requires an extra probability charge.

## Proof

The physical frame retry lemma identifies the place, failing stage
and nonce. The replay theorem bounds its index by the stratum. Cover
that failure by the corresponding field and bound the four field
events separately. An ineligible field has empty event. Apply the
scalar frame inequality with a false exceptional-set predicate and
the upper bound on the unfiltered pick probability. This argument
uses the failure-log job throughout.
