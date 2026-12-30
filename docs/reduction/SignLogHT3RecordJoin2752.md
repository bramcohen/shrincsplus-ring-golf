# Joining the frame five handoff to the root at 2752

## Approach

Use the actual handoff state at 0x5cb8 and the two remaining budgets.
Keep the exit tree and mark outside the fixed segment so that the caller
can use the top price in the boot proof. A closed startup path needs no handoff.

## Estimate of the truth

The frame five execution uses at most 33208 blocks and 3308642835 ordinary
cycles. A prefix costing at most 575843 blocks and 1099880017 ordinary
cycles therefore fits the whole tree allowance. The statement also accepts
larger prefixes when the two actual table lengths reduce the suffix cost.

## Math for the proof

The handoff packages the installed caller, frame five sizes and header,
the two pending levels and the live whole-record invariant. Apply the
record segment to select the exit tree and mark for this fixed hash.

For a prefix ending in a set of possible handoffs, first distinguish
closed execution from a concrete endpoint by induction on FixedSegment.
An ordinary step or hash has exactly one continuation. Weakening only
enlarges costs. A closed prefix can use any tree and mark. At a reached
endpoint choose the witnesses of the suffix and bind with equality to
that state. The two handoff inequalities permit weakening the sum to
609051 blocks and 4408522852 ordinary cycles. This price stops at the return PC.
Caller setup and the return branch use the separate packed return proof.
