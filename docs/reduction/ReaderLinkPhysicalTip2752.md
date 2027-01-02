# Selected terminal at an actual report

Strengthen paid_record_with_trace at its successful branch. Keep the
original theorem as a projection. For the same trace, b and seenMap,
let t be any successful Report reached from the caller o by a prefix
under stop l. For any picked pairs at t on x.p and index f equal to
row x.p l, the selected depth-zero value at t is a PaidTerminalNode
of that very record at f.

First, two prefixes from o ending at successful result PCs with
Attached.Inputs at the respective endpoints end in the same state.
Indeed let the lengths be n and m. Apply cut_avoids_result at n,
giving a path of length j to an endpoint. If m > n+j the longer
prefix contradicts the unused fuel at the endpoint, by comparing
Prefix.finish there with the second prefix at zero extra fuel.
If n < m ≤ n+j, take the avoiding prefix of length m-n. Appending
to the first prefix gives length m, so prefix_unique identifies its
state with the second result PC, contradicting avoidance. Exchange
the two prefixes to obtain equality of lengths and use prefix_unique.

Use the builder, setup and finish paths for the first prefix, with
build_inputs_of_won. For the second prefix obtain inputs from the
entry request, report frame and its selected cursor and pairs as
in PathWindow.report_cut. Rewrite the report state to the finish
state by the preceding equality. Keep the supplied pairs. They
are also Picked at placeAt l f because row and hence depth agree,
and the digit bounds are independent of place. Use the actual
successful run, its coverage, showsOpp and those same pairs as the
PaidTerminalNode witness. In particular this compares the chosen
pointer directly and requires no sibling-to-selected conversion.

For either upper layer specialize the result to Search.path and
Search.report. The same covered_record argument applies to the
unchanged trace. Thus stored_node_top or stored_node_suffix gives
the actual selected terminal at the reference table, and the same
at every candidate using frame agreement.
