# Upper chain normalization in the installed posterior

astra-w21, R.13.2.2 at Bundle E 1aac672a7d. The existing
InstalledPosterior.rowDecisions gives the paid decisions the
quarter-shifted ordinary table. It does not normalize the upper chain
words. ReaderEndpoints.tau reads the zero-operand endpoints of its
input. NonceUndo.feedAt reads the packets selected by the upper walk on
the actual table. These coordinate systems need an explicit equation.

## An equivalence on the finite ordinary table

Fix the raw table and a domain containing Bank.book. Write H for the
ordinary table extended outside its domain. Define N on Tables D by

    N(h)(q) = H(UpperWalk.unmove raw H q.val).

The snapshot UpperWalk.undo raw H D has retained table some (N(h)(q)).
For an arbitrary z : Tables D let snapshot(z) have the same raw table,
unit coin, and retained table some (z(q)). Define A(z) on D to use
snapshot(z).placed at a classified chain query, and z(q) at every
unclassified query. Then A(N(h)) = h. In the classified case the
snapshot reduces to UpperWalk.undo and undoPlaced gives H(q.val).
In the unclassified case unmove fixes q, so the result is again h(q).
Since Tables D is finite, a left inverse gives bijectivity of N.
Consequently N is an equivalence and A is its inverse.

At a classified distinguished query (allSched 0).d0 k, with k in
range, N gives the physical feedAt value. The query belongs to D
by the Bank membership theorem for classified queries. Here
distinguishedAt applies to the snapshot reference, and referenceAt
identifies that reference with the value of N at this coordinate.
This is the available endpoint transport. To apply it to tau, identify
the relevant q_end with the distinguished query in its class. If an
endpoint uses another representative of that same class, a fixed
classwise swap after N can put the distinguished value at q_end. In
that version the source must identify each required endpoint's class
and prove it specifies a unique endpoint in that class.

## Message splicing commutes with this equivalence

A message query has cls = none by classify_msg and clsK. Hence changing
only message coordinates leaves mix (rawRef raw) H unchanged as a
function. At a classified query the message splice leaves its value
unchanged, and outside D both extensions use the same default. At an
unclassified query mix already uses rawRef. Thus the schedule in
unmove is identical before and after splicing.

On a message query unmove is the identity. On a classified query
unmove maps within its class by sameMove and movedClass, so it cannot
enter the message set. On the remaining queries unmove is again the
identity. Pointwise this proves

    N(spliceMsg h dummy) = spliceMsg (N h) dummy.

The last equality also holds for A, by applying the injective N and
using both inverse identities. In particular N and A preserve the
ordinary message words. The same argument applies to a fixed
classwise change of distinguished representatives, if needed above.

## Apply the equivalence to the posterior count

For each seed s use the fixed-table permutation
π_s = N ∘ shift_s. The other order is available if dictated by the
installed comparison. The count and the inverse projection use the
chosen order consistently. With the displayed order, make the tag
target t = spliceMsg (π_s h) dummy and evaluate paid decisions on t.
Evaluate the physical carry at A(t), which equals
spliceMsg (shift_s h) dummy by the splice equation. By carry_splice
and carry_shift this has the original cleaned top carry. Separately,
the message observations still read the original h. Thus the decoder
and live weight in the fixed-seed sum are the decoder and weight of
the target tag on the successful splicing fiber.

The proof of seed_mass now reindexes ordinary tables by π_s.
The product weights, restricted salt sum and decoded-ticket count
are exactly the existing ones. The refined tag retains the uniform
seed factor. The separate per-base freshness equality fixes the
raw and coin tickets first, then applies the same permutation
count at that fixed raw value. It uses the existing flat seed
marginal and the existing forward ticket marginal.

The physical tag record uses A(t) as its table, with the same raw,
coin and posterior fiber. Inverting π_s on t recovers
spliceMsg h dummy because each component commutes with splicing.
This requires no commutation between N and shift_s. The full
semantics still require the endpoint comparison above and the
matching paid owner and acceptance fields at the installed winner.
The existing build jobs check the earlier formal interfaces and
cannot discharge those semantic equalities by themselves.
