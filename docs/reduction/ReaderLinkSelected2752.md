# Terminal matches off the link event

Fix the record data R and read relation on a single usable row.
Assume no Records.Exception. For each submitted stage the service
must give either a free first read at some index or its specified
query and reply. The following implications leave the ordered case
explicit for the reader test.

For a double leaf packet p, let F be R.first at the classified
layer, tree, leaf modulo 4096 and nonce. The prescribed alternative
at the first stage is F = some p.query and x = W p.query. At the
second it suffices to know F = some q and step q (W q) equals
some (p.repeatQuery x). This second alternative forces x = W q
by step_payload on both predecessors. Thus a free first read
excludes it by leaf_prescribed and the first disjunct of Exception.
The remaining two free reads are strictly ordered if width is 119
and the selected node matches, by the double disjunct.

A provider can express the selected node as ofNat 129 v for v
below 2^128 and report only the low 128 bits of the terminal node.
LeafAnswer.bound and node_nat give the full equality. The input
must refer to the selected leaf itself. Opp at the same index can
give the sibling instead, as for left 11, right 17.

For a public key path with replies x,y,z the prescribed alternatives
are merge p = merge R.pair, repeatQ 0 x = repeatQ 0 R.keyA and
repeatQ 1 y = repeatQ 1 R.keyB respectively. Equality of merge
queries implies equality of the ordered pair. Read back words 2
and 3 for the left operand, 4 and 5 for the right. Each pair
determines its 128-bit operand by division and remainder at 2^64.
A free merge excludes the second prescribed alternative and a
free first repeat excludes the third, by step_payload and the
prescribed test. If the key matches, the three remaining first
reads are strictly ordered by the triple disjunct.

Consequently excluding ordered tests identifies the examined first
leaf query and its reply, or the ordered key pair, respectively.
No implication from a projected equality to equality of arbitrary
256-bit replies is used.
