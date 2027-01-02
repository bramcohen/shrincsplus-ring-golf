# Preserve the physical Owner call list through the paired budget

The Owner first-seek comparison already has a permitted `good` trace
on each side. The physical trace starts at the actual ring state and
reaches the exact search state of `Front`. In the subsequent paired
budget induction the physical trace is currently projected to its
`Prefix`, dropping its packet list and permission. Preserve `good`
on both sides of the existing budget witness. The endpoints, rank,
and timing inequalities stay the same.

Each predecessor of the budget preserves the stronger witness. An
ordinary Owner walk already provides `OwnerWalk.physicalRun`. At an
offer, `left.goodTotal` supplies the physical witness before the
projection, on each of the two terminal alternatives and on a resume.
The direct heap miss has `Dry`, so its physical `good` witness uses the
empty list. Append traces using `goodTrans`, and keep their existing
budget margins. At the initial seek the `Front.actualTrace` witness
supplies the physical predecessor. Any prior client requiring only a
`Prefix` can still project its first component.

Finally, the physical trace at the actual ring state runs either to a
typed selected state, or to an Owner retry cut with its frame. The
typed state already meets the Owner stop predicate. In the miss case,
`ownerCutKept` gives an empty trace from the retry cut to `0x8ce8`.
`TimedCalls.of_stopped` converts each exact stopped witness to timed raw
execution, and `permitted_off_message` applies to its physical list.
This yields a scan-free timed window to the actual typed state or
failure handler. The further last-level writer and slot guard require
the saved physical frame there. Applying the result at a canonical
reached ring also requires connecting its StageEnd to the launch and
startup witnesses expected by the paired induction.
