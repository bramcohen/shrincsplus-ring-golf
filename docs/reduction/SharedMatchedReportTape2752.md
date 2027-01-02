# Keep the matched report data on the tape to the next request

The successful A5 lower row has two witnesses needed together for pricing.
`lowerReturns` associates the raw calls with the normalized row models
and the retained archive at its physical report. The matched handoff
extends that same report by native ordinary reveal and advance steps to
the physical next request. Its current public witness retains the tape
but forgets the report's model alignment.

The report is an intermediate caller-return state. The layer's stopping
predicate includes success, miss and reject PCs. In particular the report
witness cannot be recovered simply by comparing two paths as if the caller
return were the first layer stop.

Replace the forgotten property by an explicit predicate on the pair
`(report, queries)`. The strengthened product of reports carries that
predicate as one more conjunct on the existing report witness. The
strengthened matched handoff carries it on its same pair. Its proof
destructs the product once and passes the chosen report and queries
directly into the successful handoff. It never selects a second report.
The old product and handoff lemmas are the `True` instance.

For the paid comparison choose
`P report queries := AlignedAt x.h x l y s report queries`.
Build the strengthened product from the one call to `lowerReturns`.
In the successful branch the former result supplies the original
`AlignedAt` and `heapAllowed` on the actual report's list, a timed
physical path through the reveal suffix, and the next request at that
path's endpoint. The appended ordinary steps have empty raw queries,
so they do not change the matched list. The mismatch disjunct of
`AlignedAt` is ruled out by the success hypothesis, using the model
failure statement derived from its own stopped model prefix. Therefore
the successful paired model witnesses are for the exact raw list used
in the global stage price. This does not assert that the paid list's
fresh projection is already labelled or assign a distribution to it.
