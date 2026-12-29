# Entry to a lower offer callback

## Approach

Compare short runs on the two images. Permit a final indirect jump
whose target is supplied by the old execution. Split the budget
test off the submission before checking the rest. This removes the
infeasible early return from the straight-line certificate.

## Estimate

With a zero budget two instructions select the miss path and three
return. With positive budget 22 instructions save and call, 17 build
the packet and one issues the request. This totals 40 steps and
one call on each lower layer.

## Proof

A short-run certificate checks fetch equality and absence of stop
PCs at every visited instruction. When only one instruction remains
no successor needs checking. For earlier instructions test both
successors of a conditional branch. The two-instruction budget
test has a deterministic endpoint. Remove it from the original
22-step execution by matching fetches and ordinary steps, then use
the certificate at index two for 20 steps through the indirect call.
After 17 more ordinary steps, the packet lemma supplies the call
mode, argument validity and exact input. Check the ECALL in the
logging image. The writeback gives the same answered state.
The changed return branch at offer index 35 is outside all these
windows. The empty and direct miss returns preserve memory.
