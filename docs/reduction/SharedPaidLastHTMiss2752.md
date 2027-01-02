# A scan-free terminal path for the last paid HT miss

Consider a physical lower row report with a miss tag and original level 14.
The `Back` certificate constructed by `lower_back` has paid count 15 at the
report. Replace the zero-block bound of `Back.exit` by its actual ordinary
prefix to PC `0x136c` in this case.

For a tag of four, `caller_four` is already the ordinary prefix to that
PC. For a tag of zero, `caller_zero` reaches the failure writer and
preserves the stack, paid count, and saved failure payload. Use
`SignerLog.Scan.write` with the existing `Both` invariant and scan-index
bound. Its ordinary steps reach PC `0x1450`, and its memory frame keeps the
paid word at 15 since that word is outside the history write region.
`slot_steps` then follows the exhausted branch of `retryTarget` directly
to `0x136c`. Concatenate the ordinary caller, writer and slot steps.
Neither tag issues a query on its way from the report to rejection.

For an actual HT0 or HT1 request, take the report of `ht_report_off_message`
with its timed trace and preserved frame. The frame transports the count
tables to the report, so `lower_back` applies. In the miss case concatenate
its ordinary prefix to rejection with the timed HT body prefix. It adds no
requests, so the complete local run from the request to the rejection PC
has exactly the same scan-free request list. In a global run started at
that request, `timed_calls_after` identifies the physical rejection time
and the local list. `no_ready_on_paid_interval` then excludes Ready anywhere
through that time. At any later unfinished time, `ready_clock` still
excludes Ready because the block count is fixed from rejection onward.

This closes the final-level Ready exclusion for a physical HT body that
reports a miss, including any early candidate stop within that body.
Successful HT bodies can continue into another paid stage; their global
Ready exclusion requires concatenating the following paid suffix as well.
