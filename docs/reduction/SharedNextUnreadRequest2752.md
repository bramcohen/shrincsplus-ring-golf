# Determine the next unread request by replaying known replies

After fixing the common builder fiber, the raw stage can still issue
requests whose replies are already determined. Such requests must be
replayed, since their machine work is charged, but they need not and
generally cannot be presented as fresh coordinates to the ordinal
exchange.

For a computation `P : OracleComp HashSpec α` and a partial answer
function `known : Query → Option (BitVec 256)`, define
`nextUnread known P` by folding the computation. Pure return gives
`none`. At a query `q`, if `known q = some a), evaluate the next
folded continuation on `a`. If it is `none`, return `some q)
immediately. The fold never consults a completion of the partial
answer table.

Suppose `h` agrees with every defined value of `known`. When the fold
returns `none`, all requests of `P` under `h` have a defined answer
equal to the actual reply. When it returns `some q), the ordered
actual query list can be written `pre ++ q :: tail`. Every request
of `pre` has a defined actual answer, and `known q = none`.

Induct on the oracle computation. At a query with no known answer,
choose the empty prefix and the query as the first missing coordinate.
At a query with known answer `a`, agreement gives `h q = a`.
The actual oracle computation therefore follows the same continuation
as the fold. Cons the current known query to the induction prefix,
or to the all-known list if the continuation returns `none`.
The fold's specified request is uniquely characterized by that first
missing position, although the same coordinate may appear later.

Initialize `known` with answers from the builder observation and
with the fixed outside-domain answers. After a fresh reply, update
`known` at the returned coordinate and restart the fold from the same
initial request state. Agreement is preserved by each update with the
actual reply. Induction on the reply list shows that these updates
reproduce the first-occurrence projection of the physical query list.
The fold provides the causal query selector for the next ordinal
step. A site label still requires the separate installed
packet/ordinal correspondence. Reusing a known query is allowed by
the fold and does not imply that two distinct assigned site labels
may share an independent answer.

The request list in these statements is
`Uniform2752.Asked.calls`, which returns `List Query`.
`Alias29.Contest` also exports a numeric `calls`; the Lean source
uses the qualified list name to keep the intended statement explicit.
