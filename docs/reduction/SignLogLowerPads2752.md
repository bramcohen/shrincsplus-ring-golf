# Carrying packed words through a lower failure

## Approach

Use the packed retry frame from SignLogCapFrame2752. Retain the separate
27-word log proof. Strengthen the successful handoff premise with equality
of the 36 path pads, since the general handoff frame excludes some pads.

## Estimate

The four quotient words start at 5008 and end below 5040, hence below
0x2000. The remaining words are at 0x70010 or in [0x70c98, 0x710e0).
Both sets lie in the leaf builder's protected ranges, with no additional
execution steps, calls or cycles. No instruction at the slot test is
needed for this preservation claim.

## Proof and Lean cost

In the leaf case split the seed predicate into saved path, the two low
words, and packed words. Apply PackWord.bounds once in the last case.
The two inequalities above imply the first or second disjunct of
LowerLeaf.All.Protected. A single linear arithmetic goal replaces an
enumeration of addresses. For a handoff pass SamePads directly to
retry_handoff and project the resulting full frame. A trace retains
the same execution witness and uses the strengthened handoff lemma.
A retry that needs only the refusal region injects it into the left
side of the new region-or-packed disjunction. The failure prefix still
uses the saved path projection and a budget of 45 steps after the cut.
All remaining changes are projections or applications of existing proofs.
