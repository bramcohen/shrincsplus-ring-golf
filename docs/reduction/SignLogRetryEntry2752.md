# Retry argument at the counted scan entry

## Approach

Specialize the physical prefix comparison to the saved scan invariant.
Use the paid result at the actual digest and salt. Only nonfinal
visits need the retry comparison.

## Estimate

The stage comparison already reserves the writer and restore
instructions. No additional allowance is needed here.

## Proof

Expand the paid result to the first failing stage of the composed
program. Apply the reached prefix comparison and then the physical
resumption theorem. This supplies the retry argument of the counted
path theorem alongside its separate successful-exit comparison.
