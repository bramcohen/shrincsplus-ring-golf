# Register and offer information at the stopped return

Strengthen the live walk only, leaving the cost statements unchanged.
At its first cut use the following early alternative alongside Five.

    ∃ v, TopCall.Returned v t ra 1 (TopCall.pair v) ∧
      v.getReg .x2 = r.getReg .x2 ∧ Records v ∧
      InList v 2 (v.getReg .x17) ∧ InList v 3 (v.getReg .x18)

All four additional clauses are projections of the same RootOffer, since
x2 belongs to kept. Retain them until the terminal split. The direct
return preserves x2 by TopCall.Returned.regs. For the Five exit carry
the equality explicitly in the scan alternative. JAt.regs at the final
frame-two input compares to the original seek, since x2 belongs to
jkept. Batch.regs preserves x2 to Ready. Both terminal branches use
Root.Returned.regs including the Accepted extension. Hence

    WalkReturn r t → t.getReg .x2 = r.getReg .x2

and the stack field of Loaded finishes. With the caller frame argument
this leaves exactly SelectedCells at successful endpoints. Apply
roots_of_cells before hitOfRecords. This reduction needs no hypothesis
about record validity on failure.
