# A successful owner list reaches a typed return

## Approach

Track the actual owner search from each remaining suffix. A move
supplies a stopped prefix to the next callback and the completed
callback's stopped prefix. Use the owner's refusal counter and its
slot count. The owner return proof provides a typed result on
selection and an invariant for the remaining suffix on resume.

## Estimate

The callback consumes one slot. A successful suffix following a
nonselecting head is nonempty, hence the slot debit cannot be the last.
The invariant charges the sum of both prefixes and the remaining
allowance. The final opening and pack need 84,845 steps.

## Proof

The owner gate compares the actual status with the head of the pure
list. A successful list excludes a four. On selection, require the
two-child veto to be absent, and pass the typed return to the checked
opening lemma. On resume the new refusal count is the one for the
successful suffix. Induct on its length and concatenate the prefixes.

The move invariant is an explicit input. In particular the theorem
does not derive a typed opening from the status bit alone.

## Lean

SignLogCapOwnerWin2752 defines the owner invariant and proves typed_win.
The script checks that arbitrary nonnegative charges telescope to the
first allowance, including the final opening.
