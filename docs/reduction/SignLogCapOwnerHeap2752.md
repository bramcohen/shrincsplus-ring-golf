# Owner heap handoff for the capped first pass

The heap traversal spends its own step budget up to a positive-count
offer. The state records both base registers, the return link, a valid
pair, the half-decoder table, and absence of a veto. The callback
supplier may require an additional invariant J for the typed return.
A resumption restores the traversal invariant for the suffix of the order.

Composing one such traversal with one callback constructs Ordered from
SignLogOwnerFirstPass2752. Traversal and setup together may use 700 million
steps. Charge at most 12,265 per callback and reserve 84,845 for packing.
The check evaluates the worst endpoint at 1,150,000 offers.

Heap and Handle are hypotheses of this adapter. Neither existence nor
the nondraw probability bound is implied by the step arithmetic.
