# Agreement of both complete top passes at reached receipts

W21.168 on 55723d205, specializing NonceFullPass2752. In TopReplay use

~~~lean
theorem passRead (T : Top.Mem.Leaves) (h g : Hash)
    (eq : ∀ q, DirectGate.Direct q → h q = g q) :
    evalWithAnswerFn h (Top.fullPass T) = evalWithAnswerFn g (Top.fullPass T)
~~~

For each kind 1 or 2 wireCircuit call take the classifier projection
from treeCircuit and the zero low byte from packHdr0_fields, query_word
and Physical.word_zero. The block count is one. This supplies both
fields of ScanQueries Direct. Apply scan_queries and the induction of
treeList at Direct. Use evalList with the given agreement. A reached
receipt already has DirectReads on every Direct request, so this
specialization does not require a separate Away proof.

In paidComparisons rewrite inputLeaves by At.commonTop before applying
passRead with both DirectReads through the reference hash. Apply topFields
with Shared.place and both launches. Remove top and topPath from PaidCells
and use the derived fields for the launch target and RemainingCells.
