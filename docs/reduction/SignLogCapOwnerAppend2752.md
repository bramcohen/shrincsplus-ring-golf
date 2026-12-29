# Appending a fresh owner draw

## Approach

Use the actual insertion routine with the selected and opposite banks.
A single pool covers reachable descendants in both banks and the incoming
entry. The pool gives all the payload separation required by the routine.

## Estimate

The full chain can contain at most 255 old records before accepting
another. The earlier instruction bound of 2571 counts insertion and
the three return instructions. The check exhausts both orientations
and all old lengths from zero through 255.

## Proof

Group freshness and the length bound come from the stopped list. The
frame pointer and tag register select its bucket. Apply the dual bank
lemma to the two physical directories. Reattach both forests, transport
the incoming tag, and rewrite the selected prefix by the new-entry identity.

## Lean

SignLogCapOwnerAppend2752 stops before the root raises the frame. The
conclusions about the raised state refer to its memory only. The input
still requires the prepared child record and disjoint terminal slots.
