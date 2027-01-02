# Identify the first open scan return after a failed report

An open state at PC `0x1238` need not be assumed to carry a
typed `Ready` record. For the installed image, PC alone suffices
for the first thirteen execution steps at that address: the first
twelve instructions copy the counter and set up the HASH
arguments; the thirteenth is a valid one-block HASH. The existing
`LogCap.call` uses the `ScanAt` premises to identify the query,
but the physical arguments at `atHash s` are fixed constants.
Build the same `Call` with query `hashInput (atHash s)` using
the decoded instruction at `0x1268` and the fixed mode, buffer
addresses and length. This shows the later prefix is open, with
one more block. The prefix-PC calculation in `FreshScanQuiet2752.md`
also holds from any state at this PC, because its symbolic
prefix certificates use empty obligations.

## Paid report path

Suppose a reached failure has produced `Back` at time `r`
with the actual status zero or four. Suppose the phase's
first stop `t` is open at PC `0x1238` and `r ≤ t`.
`Back.exit` is the existing zero-block `FixedSegment` to
`Cut Ready (i+1) (j+1)`. Apply `FixedSegment.reach_after`
at the evaluated report time. It yields a time `u ≥ r`
with block count at most that at `r`. At `u` the execution
is terminal, it is at the rejection entry, or it is at an
open typed paid `Ready`.

For a terminal `u`, openness of `t` implies `t < u`.
The PC-only scan at `t` forces openness at `t+13`. If
`u ≤ t+13` this contradicts termination. If `t+13 < u`,
the extra block contradicts the report path's block bound
at `u`. At a rejection entry, `runBlocks_eq_at_reject`
extends the report bound to every later time, so the
scan block at `t+13` again gives a contradiction, whether
that time is before or after the rejection entry.

For a typed paid `Ready` at `u`, its PC is `0x1238`,
which is an abort hit for the phase. If (u<t), then it
is earlier than the selected first stop and lies after
the phase start, since `u ≥ r`. This contradicts
first-hit minimality. If (t<u<t+13), the scan prefix
PC at `u` differs from `0x1238`. If (t+13≤u), the
extra scan block contradicts the zero-block report path.
These observations force `t=u`. Transfer the typed paid
`Ready` record to the actual first stop and use
`failed_fee_of_installed_stop`.

This argument acquires the paid return without reconstructing
all the ordinary PCs between the failure report and the scan
entry. The remaining physical premise is an evaluated `Back`
report at or before the selected stop. For HT rows the
producer is `lower_back` on the actual `Request` and `Report`.
For the owner it is `Retry.back` on the actual typed return.
Use the report at the original row, with the same paid counters
and hash as the pricing trace.
