# Compose the physical paid lower rows

At each lower caller, assemble the ordinary reveal, the traced
request-to-report run, then either the next handoff or the failure
return. This proof accepts the actual launch and an original bank
witness. It keeps the same row objects used by the existing caller
comparison.

## Query spans

A query span from `s` to `t` consists of an ordinary instruction
count, an ordered list of queries, and the two prefix predicates under
the false stop guard, with every query's first word different from
three. For `Steps`, the list is empty by `ordinary_prefix`. To join
spans, add the counts and append the lists. List membership in the
concatenation picks the corresponding tag proof. A permitted
stopped prefix gives a query span via `unstop_trace` and the first
conjunct of `permitted`.

## Keep the physical success edge

In `Search.pass`, the existing computation starts at the report
and returns a `HandedAt` at the physical path endpoint and the next
request. Use `cut_framed_steps` for the ordinary report-to-path
run and `suffixCountedSteps` for the ordinary path-to-next-request
run. Keep each witness alongside the unchanged `HandedAt` inside
the postcondition of `Issue.Pass`. This is the same path the
comparison uses to identify `treeRun` and its cost. The old
`Search.pass` is the projection that erases the two `Steps` facts.

Use the same three specializations of `Pass.transfer` as in
`Search.carry`. The result is `HandedAt` at the same states as
before, with the two actual ordinary runs. At the next layer the
second witness is the reveal prefix before its request, so it
belongs to that next layer's query span.

## The three-layer chain

At a layer fix its `Entry` and a quiet path to the request state
from the incoming cut. The `lowerReturnsTraced` supplier gives
the physical report, its exact query list and the matching `Search`
record. The local span to the report is the quiet lead followed by
the classified search.

If the selected record fails, `Search.compare` gives status zero
at the same report state. Apply `lower_back` there and
`Back.zero_kept_steps` from that report. Its bank premise comes
from composing the original bank witness with the search record's
`BankFrom x.old`. The endpoint is the next ready state with its
failure history and bank, or the rejection entry. The resulting
span includes all queries from the layer entrance to that endpoint.

For success, append the quiet report-to-path run and keep the
following request state, `HandedAt` and the quiet reveal into that
request. At HT2 the reveal is reflexive, since the launch reaches
the request directly. At HT1 and HT0 use the just-kept reveal and
build the same `Entry` as in the existing caller ladder, using
`banksOfStep`, `handedStep`, and the established 567 and 346 step
bounds. Compose the earlier spans with the first failure, or
with the HT0 success entrance to its ring. In the latter case the
remaining reveal is the 359 ordinary steps into the ring state
and the HT0 `HandedAt.next` is the exact input to the owner
receipt. Exposing the owner return through the same scan-cut
predicate is the next step.
