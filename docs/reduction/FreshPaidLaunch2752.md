# The first fresh request uses the live cut's selected place

At an installed live cut, use the `ScanAt` with history
`fsAt` rather than an arbitrary witness of `Ready`. By the
definition of `fsAt`, transport the existing `Ready` witness
to `seedHash` with `scanAt_congr`, choose its history there,
and transport back. The actual `physKind` uses this history
and the reply at the same live scan. If it is `.fresh w`,
`pick` gives a place `p` that is not excluded, and its
installed width is `w`. The physical selector returns `p`.

Retain the selector result in the two branches of
`ScanAt.tail`. In the direct skip branch `pick` is empty.
In the checked skip branch `select'` is empty and is the
same filter as `selectPhys`. In the paid branch retain
`Paying` and the successful selection for the very same
`ScanAt` and history. The old `ScanAt.tail` follows by
forgetting this refinement. On the fresh slice neither
skip branch applies. Thus the ordinary scan suffix reaches
the actual `Paying` state, with the same `p` selected by
the cost's fresh-width event.

Now `launch_with_decode` advances that `Paying` state to the
HT2 `Request`, preserving the typed decode and count table.
The scan suffix, decode and launch are ordinary steps.
The evaluated split at the live cut identifies the
post-HASH state with `reply` at `cutTime + 13`. Apply
`Steps.execute` to the concatenated ordinary suffix and
split again at the post-HASH boundary. This gives an open
HT2 request on the actual run with no additional blocks.
The proof retains the original cut, history, selector,
paid state and decode as witnesses for the concrete row
report. It does not identify a later HT report merely
from its existence on some bounded continuation.
