# The first scheduled shared stage starts open at its designated row

Fix a live canonical cut at time `c` with the selected shared stratum `s`.
Suppose the installed execution is terminal at `CYCLE_LIMIT`. The conclusion is
that `prefTime s i` is below the limit and open, satisfies `StageEnd` for `s`,
and satisfies neither successor `Cut` predicate. In particular the initial
installed `FailC` test is false.

## A padded native witness

The canonical paid launch has an open state at `a = c + 13` immediately after
its scan hash. From that state the launch to the initial HT2 request emits no
queries. For the required stages up to and including `layerOf s`, use the
normalized inherited pass at that stage and the matched A5 handoff. The input
for HT2 is zero. The input for each following stage is exactly the normalized
chosen target supplied by the preceding handoff. Concatenate their timed tapes
with the query-free launch. Each paid row excludes the scan-message family,
so the concatenation excludes it as well. The endpoint at a raw time `b ≥ a`
is open and carries the canonical scan, selector, physical `Following` and
`Tables` facts for `StageEnd`.

The `Following` state has a concrete open continuation of `k ≥ 13` steps
whose requests still exclude the scan-message family. For HT1 and HT0 this is
the counted leaf builder, retaining the unfinished endpoint already in its
`TimedCalls` witness. Its at least thirteen calls require at least thirteen
steps. For Owner this is the metadata path, which has at least 901 ordinary
steps and no queries. The global execution thus remains open through `b + k`,
and all queries from `a` through `b + k` exclude the scan-message family.

## Competing stops

Every `r` in `[c,b]` is open by backward persistence. Also `b < CYCLE_LIMIT`
by backward persistence and terminality at the limit. At `r = c`, the current
Ready state excludes Ready for index `i + 1` by the scan counter identity. At
`c < r ≤ b`, any Ready at index `i + 1` would issue its scan-message request
at `r + 12`, with that call included by `r + 13`. Since `a ≤ r + 12` and
`r + 13 ≤ b + k`, this contradicts the tape's exclusion. This applies to
both successor levels and requires no identification of the later paid stop.

Rejection at any `r ≤ b` is also impossible. At the rejection PC the native
closing segment has zero blocks and at most three ordinary cycles, so in four
raw steps it is closed. An unfinished four-step run would have spent at least
four cycles. Splitting at `r` would therefore make the global run closed at
`r + 4 ≤ b + k`, contradicting the open padding endpoint.

The witness at `b` makes the minimum defining `prefTime` exist. Its minimum
lies in `[c,b]`; on that interval the exit and both `Cut` alternatives have
just been excluded. Hence the minimum is an open `StageEnd` of the designated
row, with neither `Cut` predicate holding. This argument does not need to
identify the minimum with the particular native witness time. The context
conversion `readyC_iff` gives `¬ FailC` at `e0C` for the keyed run. At any
later reached stage the preceding `PassC` already supplies openness and
excludes `readyC` at its start.
