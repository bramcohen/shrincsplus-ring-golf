# Carrying packet permissions through the installed offer loop

The fixed bounds and stopped request trace in `Offers.Span` concern one
physical segment. Keep an optional predicate on each request of that same
trace. Its default is always true, so existing users can still obtain the
original trace witness. Sequencing two spans with the same predicate
preserves it by splitting membership in the concatenated request list.
Budget weakening retains the original witness and permission proof.

Pass the predicate through the lower `Search`, the initial span, and the
offer-loop induction. Each iteration consists of a tree search and a
callback. The latter has exactly `offerCalls l s`, so its proof needs only
the predicate on this empty or singleton list. The recursive case still
decreases the slots by one. The cost estimates, endpoint frame, and search
outcome use the same proofs and witnesses as before.

For deterministic heap search, `search_det_frame` gives the exact
`trail` as the request list of its span. A property of all such trails is
therefore sufficient at the initial call and at each resumed root search.
The ordinary setup and transfer to the callback contribute empty lists.

For an arbitrary signer entry state, choose the predicate of being outside
its message region. The deterministic trail has this property by
`search_trail_off_message`. In the nonempty callback case its single
packet has this property by `offer_query_off_message`. The resulting traced
deterministic search through all callbacks avoids that region, with the
same paid price and report frame. In the physical HT body, join this with
the separately proved builder permissions to obtain message exclusion
for the entire timed body list. The row report can therefore carry either
those permissions or the stronger no-message result for a chosen entry,
without changing existing report callers.
