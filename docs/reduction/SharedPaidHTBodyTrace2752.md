# Exact installed HT0 and HT1 row-body traces

The metered `lower_supply` is sufficient for the hard cost bound. An existing
second route gives the exact query list at HT0 and HT1. Use
`LogHeap.Logical.Traverse.result_ht0` or `result_ht1` after building the row.
These theorems return `Offers.ResultAt`, whose `Span.path` carries the
stopped `Prefix` and `TracePrefix` for the complete offer search. They take
the resume PC, environment, and zero pad, exactly the three facts supplied
by `after_builder` for an installed `Request extra`. No additional search
law is required. The `ResultAt` `Report` is from the builder endpoint, so
move its initial frame back through the builder using the `Preserved` fact
from `after_builder`.

Keep the raw call list of the builder used in `LogCap.built`. The launch is
four ordinary instructions, and `SignerLog.Leaf.build` already returns a
`Leaf.Trace` from the launch endpoint to the built endpoint. Every
`Leaf.Trace` gives a raw `PrefixCalls` witness by induction: an ordinary
segment contributes the empty list, an `Issued.QueryAt` contributes exactly
its query after rewriting the hash input, and composition concatenates the
lists in execution order. Purely forgetting the trace recovers the original
`built` theorem.

Convert the `ResultAt` stopped trace to the raw prefix by
`raw_calls_of_stopped_prefix` and concatenate it with the builder's prefix.
The resulting raw request list is on the same path as the `Report` and the
fixed-bounded run to its endpoint. The numerical bounds are unchanged:
the `ResultAt` row search costs are definitionally the two pairs `search l`,
and `accounting` adds the builder costs and removes the charged handoff
allowance. This produces an actual exact prefix for the body from an HT0 or
HT1 `Request` through its `Report`.

For request permissions or ordinal labels we must inspect the witness lists,
including the leaf builder list. The deterministic tree-search rules already
expose a per-phase list, and `taggedSearch` gives its packet permissions when
the saved tree number is identified with the place. The body trace theorem
itself needs neither a permission assumption nor an ordinal labeling.
