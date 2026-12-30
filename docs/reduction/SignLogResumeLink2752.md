# Exact exit transfer at a continuing retry

## Approach

Start at the retry join with the updated bitmap and append log.
Assume both remaining counters are positive. Use the instruction
trace for the slot test, restore and salt test, retaining the
exact exit transfer to the next live scan state.

## Estimate

The join takes exactly 32 instructions. No hash call or rejection
branch occurs under the two positivity hypotheses.

## Proof

The paid counter leaves room and the saved index is the next salt.
The restore trace preserves all log slots. The incoming live state
supplies the saved words, the old tape prefix, and the mark table.
Update one tape position, prepend the failed pair and use the two
history representations in the restored machine. The resulting
live witness has the prescribed history and the trace gives an
exit link for every remaining instruction fuel.
