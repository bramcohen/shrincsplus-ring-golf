# Owner root-bucket receipts by the unvisited suffix

The root bucket loop has fixed inventory and cache credits.
Let B be their sum. Each reachable bucket state has an unvisited
suffix xs. Prove by induction on xs that the physical execution
from that state has an Owner terminal receipt bounded by
B plus its remaining offer slots.

The root scan already exposes `RootScan.dryLeft`. With an empty
suffix, the four instructions advancing the root cursor are
ordinary. Their write changes the cursor only. Apply the
empty-bucket continuation at the advanced state and prepend
the two empty tapes. The offer credit is preserved by both moves.

With a head followed by xs, the five instructions entering
the next offer are ordinary and preserve the offer credit.
Use the existing reached-bucket selection predicate and the
paired callback theorem. A terminal outcome is charged one by
`Front.offerPairBlocks`. Upon resumption the callback consumed
one slot. The 19-instruction reload is ordinary, preserves the
counter, and reaches the physical state for the inductive
hypothesis on xs. Prepend the reload, the offer, and the entry
and root scan in that order, composing retry frames with the
same tape witnesses.

The empty continuation is the only connection left to a fresh
root search. It supplies the same B with whatever offer credit
remains. A selected terminal endpoint is recognized by the
existing paired read and typing proof; nothing about a model
lane's block count is used.
