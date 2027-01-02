# Retaining tables and requests through the installed HT handoff

The deterministic search proof already has the full frame needed by the
paid handoff. At `Offers.supply` the loop returns `End p l t v`, including
`Preserved t v`. Composing it with the initial frame gives
`(done.pre frame).frame` at the same endpoint as the fixed and traced
`Span`. Retain this field before projecting to the weaker `Report`. The
existing `ResultAt`, `supply`, and `result_root` can keep their types as
projections. The stronger deterministic result has the same premises.

In `ht_report_with_timed_calls`, compose this full search frame with the
builder frame from `after_builder`. It follows from `Preserved.counts`
that the installed count tables at the request remain valid at the report.
This is stronger than the `Report` frame alone, which does not mention all
the count cells. Both the tables and the request list belong to the same
endpoint.

On a successful report, `PathWindow.report` supplies ordinary `Steps`
to the following handoff state and the `Handoff` witness.
`handoff_tables` preserves the count tables across those instructions.
Compose the timed request trace with `TimedCalls.of_steps`. Its recorded
list at the following state is still precisely the body list, since the
handoff has no hash requests. The same argument composes the fixed body
price with the existing zero-block handoff price.

The return on a miss is covered by the existing zero-block `Back.exit`
path bound. The timed assertion here concerns the successful handoff.
The miss endpoint or rejection needs its own timed terminal witness before
using it to close the last-level Ready exclusion.
