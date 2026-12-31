# Cost plan for the leaf trace

The mathematical construction is in SignLogHT3LeafSeek2752. Keep the
interpreter proof independent of all numerical loop sizes. A fragment
carries Retained.Trace and an ordered sublist of its calls. Eliminate
the existential prices only when applying CallTrace.of_run to split
at the fragment endpoint. This already covers arbitrary remaining
fuel. Compose with List.Sublist.append. At the outer boundary
execute_compressions and compBlocks_eq_calls_add bound the machine
list length by the block count. Apply leaves_calls after one generic
induction relating the two query counts. Equality of lengths closes
the inclusion even if repeated inputs occur.

For the group PRF specialize SimRun at its exact cost before looking
at any group. Its residual fuel is zero. For chain rounds isolate the
single ECALL between two traces and reuse endpoint uniqueness. Prove
one symbolic suffix and one symbolic Via induction. Use the existing
price recurrences at group boundaries. Keep lists of coefficients,
answers and earlier endpoints as variables throughout. Use separate
declarations for each level of the walk, without reducing a concrete
walk or the loaded code.

For transport use one induction on symbolic fuel with a hypothesis
on proper source PCs. Carry the cost of the evaluated execution in
the statement so there is no recursion on a numerical budget. Project
the actual endpoint and count only after applying that lemma. For the
installer separate the frame, tip records and initial representations,
using the same indexed readback for each. Compose the four path pieces
by transitivity. The final instantiation of the return wrapper uses
only the two interval comparisons for the boot span, two literal seed
addresses, and the loader fact at LOG.
