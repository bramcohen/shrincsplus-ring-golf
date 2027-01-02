# Exact request list of the lower paid callback

Keep the existing `oriented_price` block and instruction bounds and add an
exact raw `PrefixCalls` witness ending at the same state. The witness carries
a request list `qs` which is empty or the singleton beginning at the input
state, `[query (parent l) s]`.

The short and exhausted branches already produce a single ordinary `Steps`
witness by `recover`. The raw prefix of those steps has the empty request
list. In the live branch, use `priced_enter_raw_calls` for the request,
and form the same ordinary continuation `body.steps.trans ret` that appears
in the fixed-segment proof. Its raw prefix has an empty request list. Append
the two exact prefixes with `PrefixCalls.trans`. The resulting list is the
singleton offer request. Neither the continuation bound nor the `End` and
`Again` alternatives changes. The existing theorem follows by projecting
away the trace, so its callers can keep their present API.

By `offer_query_off_message`, every request carried by this witness is
outside the message region. The trace also preserves the order and exact
packet of every actual callback request when these prefixes are concatenated.
For the whole search loop, its search chunks between callbacks still need
exact request prefixes. Hard block budgets alone do not provide these lists.
