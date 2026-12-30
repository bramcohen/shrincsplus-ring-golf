# Carry transfer at a successful lower tree

## Approach

A representative pass supplies the success flag and records oracle answers.
The selected leaf uses those answers to compute the next target. Compare
one pass at a time with the live machine, using a relation between the
incoming target and the physical state at each boundary.

## Estimate

It suffices that the selected pass asks a subset of the representative
queries. Multiplicity and order do not matter because the table is fixed.
Only the successful branch needs a target. The budget is the sum of four
local bounds and one instruction for the final ECALL.

## Proof

Induct over oracle programs to convert trace containment to the replay
premise. Apply the recorded leaf evaluation rule and project the flag and
carry. If the flag holds, pass the selected target into the next relation.
Apply this rule at HT2, HT1 and HT0 in that order. At the owner exit the
PC determines the fetched instruction, so the PC and two register
equalities imply the halt comparison. Add the local bounds in execution
order. The transfer assumes local trace containment and the physical
simulation at each successful layer. These obligations remain open.
