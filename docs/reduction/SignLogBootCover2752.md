# From the count return to the actual exit at 2,752

## Approach

Keep the stopped startup used by the normalized program and the
live physical scan as two witnesses. The former fixes the guarded
visit result. The latter is the input to the actual execution.
The progress induction only requires them to share the same hash,
loaded entry and mark.

## Estimate

The startup allowance a includes 3647 instructions after the count
return. If a is 2^30, the earlier prefix has 1073738177 instructions.
With b = 2000000000 − 6222 the room calculation is example_room
in SignLogActualCover2752. These allowances are conditional bounds.

## Proof

Apply from_counts to reach a live scan with the saved path invariant.
Its records projection and saved_tables supply the two structural
inputs to the progress induction. For a selected HT2 entry the raw
paid result already uses the normalized program. Thus the success
proof needs no second application of the launch guards. Extract the
three flags and successful owner result, compare the final halt
fields, and apply the link for the stopped chain plus the final
instruction. The designated retry implication is unchanged.

Use splitPaths and LowerPaths.paid with the normalized startup,
then issue_fuel on the live physical scan. Composing the physical
prefix link gives success at the interpreter limit whenever the
abstract loop succeeds. This contradicts missing output. The
result uses a count-return certificate, common startup calls,
reached stage guards, halt-field comparison and retry progress.

## Lean

SignLogBootCover2752 provides Issue.at_entry, counted_paths and
counted_gaveUp. For a common startup endpoint, front_of_resume
provides the original Front interface as well.
