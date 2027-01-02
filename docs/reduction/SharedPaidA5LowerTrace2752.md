# Retain the physical report tape through the A5 lower comparison

The A5 induction can use the physical Owner trace only after the
actual HT handoffs provide its `Launch` and `nextReady` witnesses.
`LowerReturns` already supplies a physical `Prefix` to the report,
and the query list carried by `AlignedAt` is the physical list as
well as the one used in the models. The proof constructing that
witness currently drops the equation certifying the physical list.
Keep it at the same state, fuel, and report.

In `lowerReturnsOfRecords`, let the builder tape be `qs` and the
actual selected/missed search tape be `rs`. The builder's `path`
contains its `TracePrefix` on `qs`. `Builder.setupSeek` supplies an
empty `TracePrefix`, and `FinishRun.path` supplies its `TracePrefix`
on `rs`. Compose the three trace equations with `TracePrefix.trans`
and simplify `qs ++ [] ++ rs` to `qs ++ rs`. The existing `allowJoin`
certifies exactly the packets in that list. The construction works at
the same arbitrary fixed answer function `f` as the original
`LowerReturns` contract. Keep the old model comparisons and project
away the extra trace only at callers that consume their old inputs.

For the concrete global run, `TimedCalls.of_stopped` applied to this
physical `Prefix` and `TracePrefix` produces an unfinished report at
the actual time and an exact raw continuation list. `heapAllowed`
then yields `permitted_off_message` for every packet. This is the
report to which `matchModels` attaches the base and chosen outcomes.
The stopped trace of the isolated model is insufficient by itself:
it neither identifies the actual report state nor proves the raw
packet list leading to it.

For the subsequent comparison, the actual report-to-reveal walk and
the reveal-to-handoff suffix are ordinary. `cut_framed` can keep the
native `Steps` transported from the same `Lower.to_reveal_framed`
witness used to build its stopped prefix. `suffixCounted` can keep
the native steps of that same copy and advance. Attaching the empty
raw traces to those two existing results therefore preserves the
actual `nextReady` witness, including its banks, target, and counted
return. The miss handler's ordinary steps can likewise be added to
the same report. This further wiring is separate from the initial
report trace and from the invariant identifying a canonical live
cut with an A5 launch.
