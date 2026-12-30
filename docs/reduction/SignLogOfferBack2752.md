# Return from the lower offer callback

## Approach

Isolate the changed branch at index 35 of each offer. Restore the
same register snapshot for all statuses. Treat refusal as an immediate
zero return. Transport the other decisions through the shared suffix.

## Estimate

Thirteen instructions prepare the branch. A refusal then takes one
branch and the three-step miss return, for 17 steps. Other statuses
take 15 steps through the second test and at most ten more. None of
these steps calls the oracle.

## Proof

The restored temporary equals the callback status minus four. On
four the new branch advances 80 bytes to index 55, overwriting the
status with zero before returning. Otherwise both images advance to
36 with the same restored registers. Remove the common 15-step
prefix from the original runs. For veto and the last rejection, check
the remaining five instructions. For a continuation, also remove the
two-instruction count test. The remaining seven or eight instructions
restore the ports and choose ordinary or batch seek. For a selected
offer, remove the one- or two-step twin test, then transfer the eight
instructions reading the child records and returning. These transfers
preserve the original memory and digit conclusions. On refusal the
zero return preserves the callback's memory and the saved frame.

## From a decision to a report

The original offer contract permits either a return to the caller or
a resume with a decremented 32-bit budget. On refusal the new caller
receives zero with the same protected memory. On ordinary statuses use
the original decision, the child trail in the selected case, and the
budget debit in the resumed case. Combining the 40-step entry, the
callback bound of 12179 and this 25-step suffix gives at most 12244
steps. The only missing segment in this composition is the callback
body from the answer to the decision.

## Capped image

The branch at index 45 can land on a changed instruction at the
batch continuation. Only the other arm executes index 46. Stop
the shared proof after the seven port instructions, inspect the
pass field, and transfer either zero further instructions or just
index 46. No code placement is needed at the batch continuation.
