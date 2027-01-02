# The fresh owner return has no further paid cut

Use `Opening.SelectedReturn` as the owner-stage pass test. It is
a predicate on the current machine state and includes the typed
selected leaf and opening data. The selected-return state is
earlier than the output call, but the entire suffix from there
has zero compressions. `Opening.selected_segment log_layout
tail_code` supplies a `FixedSegment` with zero compression budget
and 84,945 ordinary cycles. Instantiate its postcondition with
`False`, using `reject_post (LogCap.reject LogCap.installed.exit h)`
for the reject branch. `FixedSegment.sound` then applies at every
remaining fuel, including any truncation. This gives the zero
owner terminal charge within the existing allowance of 154.

A zero-compression suffix also proves there is no later ready
state, without a PC enumeration of the pack body. Let `t` be the
owner-return time and `B(n)` the blocks of the evaluated signer
prefix. The fixed-segment bound and the evaluated run split at
the open time `t` imply `B(n) = B(t)` for every `n ≥ t`.
Suppose that at an open time `n ≥ t` the state is ready at
either next level. On that very state `LogCap.call` executes
the 12 ordinary instructions and the valid scan HASH. The
evaluated split at `n` gives `B(n+13) = B(n) + 1`. These two
block counts equal `B(t)`, a contradiction. The comparison
uses unbounded fuel for the suffix theorem, so it also applies
if `n+13` would lie beyond the certificate's fuel limit.

Previous passed stages and `quiet_of_reached_stop` exclude any
eligible next cut before `t`. The zero-block argument excludes
one at or after `t`. Use `closingFee_of_quiet` with this combined
quiet interval, the known bound `t ≤ CYCLE_LIMIT`, and the
constant block count at the fuel limit. This gives `ClosingFee`
at the owner stop. `installedAbort` excludes a closed execution
on a passed stage. Consequently the actual owner success branch
can supply its settlement automatically once its pass test is
`SelectedReturn`. The HT pass tests and the failure-return
identifications remain independent.
