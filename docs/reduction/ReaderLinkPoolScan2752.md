# Final-table population and first reads

Let u be any PoolReadout of draw B on Ω, with replica type E.
Take H : Profile (PoolReadout.Basis a E) G D N for finite G.
For each z = (ω,i,j), put b = (u.index z).1. If L ω i j implies
H.event b (B.lastTable ω i j) = 1, then

    ∑ ω i j, ind (L ω i j) ≤ |Ω| (2^128 · 2^128) (6 N floorQ²).

Here N ≤ 2^127. Apply Profile.bound with the table as the common
coordinate, Unit as selector and residual, and the identity permutation.
PoolReadout.destinationAt rewrites the destination to the actual last
table. Each event cost is an indicator, so the implication suffices
pointwise even where L fails. Expand the product sum and cardinality.
N = Q − 6 gives the last conjunct of GridResiduals. This quantifies
over all draws with a pool readout, including the concrete one.

## Constructing the trace

Fix a fibre and let ask x i be the optional selected tree cell at step i
of the public scan on tuple x. Allow repeated cells. Assume that agreement
on the answers to all earlier selected requests on x forces the request
at i to be identical on y. All outside inputs must already be fixed
or determined by the earlier answers.

Output none if this same cell occurred strictly earlier, else output
ask x i. A surviving read is the original request with no earlier
occurrence. Two surviving reads of one cell coincide by trichotomy.
For each original read at j, take the minimum occurrence among indices
up to j, which exists since j qualifies. This occurrence survives.
Consequently agreement on earlier surviving reads implies agreement
on every earlier original read. Apply scan stability at each index
through i. Earlier request sets agree and the decision to suppress at
i agrees, proving TableTrace.stable.

Thus a single prescribed-answer hit can use any occurrence, by moving
it to its minimum. For double and triple exceptions take the chronology
of first occurrences. Moving arbitrary later repeats backwards need
not preserve the required order failure. For example the list A,B,A
has an A after B but the first A precedes the first B.
