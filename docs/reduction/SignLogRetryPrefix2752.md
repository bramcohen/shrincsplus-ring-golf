# Stopped prefixes for retry comparisons

## Approach

Use the stopped interpreter for both outcomes. The caller supplies the
physical prefix, its stack and frame on failure, and the next state with
its frame on success. A successful representative also needs trace inclusion.

## Estimate

The interpreter returns the exact prefix length at a stop when the length
fits the fuel limit. The prefix comparison consumes no retry reserve.

## Proof

For each lower tree the failure address of its stage equals the second
stop address. For the owner it is the first stop address. Apply the endpoint
identity to the prefix and project the resulting pair onto state and step
count. Transport the frame, stack and bound to that state. Use the successful
tree endpoint identity with the next state predicate strengthened by the frame.
