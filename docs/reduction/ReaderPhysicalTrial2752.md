# Reading the very same paid shot

A Realized snapshot existentially hides its paid record. Reopening that
existential cannot establish that the message, index or model entry is
the one we used to construct the snapshot.

For r : Snapshot z define r.ForPaid x by
`∃ a b i A c, CallbackAt x a b i r.after r.height A c r.kept ∧ Live.OwnerView x A c r.kept r.after`.
For any ReturnedOffer x v t, snapshotOfReturned gives
`∃ r : Snapshot x.p, r.Realized x.sk x.h ∧ r.ForPaid x`.
Use exactly the callback and owner view stored in the realization by
snapshotOfOffer, before forgetting x. Conversely, at x.p = z,
r.ForPaid x gives HasOffer x by CallbackAt.run, and a model return
`∃ j, ModelRun x j ∧ r.Returns j` by applying the peerReturn argument
to that callback. In particular the permitted trace starts at modelEntry x.

For a : Reading z let Shot x a mean x.sk = a.1, x.h = a.2.1, x.p = z,
a.2.2.Realized a.1 a.2.1 and a.2.2.ForPaid x. At x.p = z obtain
`HasOffer x ↔ ∃ a : Reading z, Shot x a` by the preceding constructions.
If Shot x a and Shot y b, x.sk = y.sk, x.m = y.m, x.i = y.i,
p ≠ z and x.h,y.h agree on Away p, then Vectors.SameControl a b.
Apply controlAway to these exact model traces, with place equality
through z. Hence for pairedFirst the sets of shots are simultaneously
empty or inhabited and every pair in their product has identical
control. The quantifier over all choices allows an arbitrary selector
*within* the fixed paid shot.
