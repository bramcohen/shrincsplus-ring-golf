# Keeping the execution time of a physical request prefix

For a fixed hash and image, use a prefix from state `s` to state `t` with
request list `qs` witnessed by a single time `n`. Require that running `s`
for `n` steps ends unfinished in state `t`, and that the calls at every fuel
`n + k` split into `qs` and the calls from `t` at fuel `k`. Using the same
`n` for both facts makes the list usable with a global `runAt` cut.

A stopped `Prefix` and `TracePrefix` with length `n` give this stronger
certificate. The stopped result at `n` is `(t, c)` with `c.steps = n`, by
applying `Prefix` at continuation fuel zero. To recover the raw state, use
`selfRunUntil_sim` at raw fuel `n`. Its continuation at a stopped result
`(u, d)` is the same raw computation at fuel `n - d.steps` from `u` on both
sides. The identity simulation of this computation proves equality of the
states and exit tags. Adding `d`'s charges on the machine side changes
neither projection. Evaluating the simulation at the fixed hash, the actual
continuation has fuel zero and is unfinished in `t`, so the raw run is too.
The call-list equality comes from `raw_calls_of_stopped_prefix` at the very
same index `n`.

A builder `Leaf.Trace` also gives the stronger certificate with its own
step count. At fuel zero, `Trace.runs` gives the unfinished result in the
reported state. For the call equality, the ordinary, hash, and composition
constructors split the raw execution at precisely their recorded step
counts. Composition of timed certificates uses addition of the two step
counts. The second part of the run executes from the first endpoint by
`evaluated_execute_split`, and the prior charges do not change its state or
exit. The two exact call equalities give the concatenated list.

The HT body certificate can carry these two synchronized facts from the
builder and search. At an unfinished global start time `a`, splitting the
global execution at `a` makes `a + n` an actual occurrence of the reported
state. At local fuel `n` the request list is exactly `qs`. Together these
facts allow an ordinary handoff from that state to be appended without
rechoosing the local time.

The `TimedCalls` proposition itself depends only on the raw evaluated
execution and its query list. `SignLogCapMomentTimedCallsCore2752`
owns this unchanged definition. `SignLogCapMomentPaidTimedPrefix2752`
imports it to prove composition and stopped-prefix construction;
the native query trace imports only the core proposition. This
changes no endpoint, call-list or fuel requirement.
