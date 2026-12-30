# Starting a pending row with child identities

## Approach

Extend the priced preparation proof with the order and position
of the two child registers. Keep the read-only register frame for
the full path, including the frame-two dispatch.

## Estimate

The bound is unchanged at 26 steps. The extra facts concern
registers already computed by the same instructions.

## Proof

Read both child addresses from the join. In a resumed row move
the saved grid through the read-only seek and apply Order.resume.
On a new draw use Order.fresh. For a completed scan only the
read-only frame is required.
