# Failure implies reachability on the reference installation

## Approach

Freeze the nonce at the outside assignment. Install one arbitrary
reference row and compare with each varying row. Keep the original
stage program and use the reference carry for its incoming state.

## Estimate

Nonce and reachability transfer pointwise. No extra probability
term is needed for the earlier stages.

## Proof

The seed is outside every row, so installing the varying row
leaves the nonce fixed. The earlier-stage location result and
agreement of the prefix hash outside the installed row imply
equality of earlier results. Inspect the first failing stage to
obtain success of all strictly higher stages on the reference
and failure of the chosen stage with that reference carry.
