# Account for the last failed append

Strengthen Spacing.indexed to the exact equation
L(j) = B(j) + 32·12250 for j = 2,3. This follows from the same
frameInterval calculation. An Update at any frame and any increment
preserves this equality by Update.first and Update.field 8.

Give each indexed child 12250 slots and take

    F(c) = 24500 − (c(2)+c(3)).

At an attempt on child j use the physical inventory and strict
END(j) < LIMIT(j). Bounds.count gives END(j) = B(j)+32·c(j).
The exact equation then gives c(j)<12250. The other child has
c(k)≤12250 by Bounds.size. Thus F(c)≥1. This pays for the
attempt even on failure. On acceptance endStep returns the new
inventory at bump c j 1. Exactly one of c(2),c(3) increases by one
and F decreases by exactly one. On failure the only continuation
is the miss exit. No later append can reuse its unpaid slot.

For an explicit induction on the projected execution take four
constructors. A finished path has zero attempts. A transition
between attempts with both child counts nondecreasing can prepend
the same attempt count. A successful attempt with room prepends
one to a path starting at the bumped counts. A failed attempt
with room is terminal and has count one. Prove attempts ≤ F by
induction using the inequalities above. For ordinary updates,
bump c j m is pointwise nondecreasing, covering updates to a
different frame and zero increments. At allocation F=24500, so
2568·24500 covers every helper call. The three accepted commit
instructions are fixed join work. The full exit before a call
charges no attempt.

This proves the attempt-count component for paths with those
transitions. It remains necessary to construct the whole execution
and its phase invariant. In the callback phase n retains at least
84845 on both sides in addition to credit. In RootScan retain both
dry prefixes with their own lengths at the same endpoints, as well
as the projected OwnerWalk used by the rank proof.
