# Realize a completed upper model as a physical catalogue

Fix the layer (l), its loaded inputs (I), and the paid place (p).
Write (k) for its layer number, (U) for `model k (number k)`,
and (w) for the nondraw word array on `Fin U.T). The encoding
(P) of a model atom is `Atom.query (load I) k p`. This encoding
is injective for these fixed inputs and this place.

Complete a hash (F) from (w) by using the mapped schedule
((t,w)mapstooperatorname{map}(P,U.mathrm{ask}(t,w))) and the
original hash for unscheduled packets. Set the abstract answer
function to (Fcirc P). The mapped schedule is fresh because (P)
is injective and (U.mathrm{ask}) is always fresh. Thus the
completed hash returns (w(t)) when a model atom is issued at (t).
By `rawPhys_packet_complete`, the concrete root child's raw lists
under (Fcirc P) equal the model's raw lists under (w).

It follows by unfolding `rootOf` and `ovfOf` that goodness and
no overflow in the slot model imply goodness and no overflow for
the abstract answer function induced by (F). Apply `model_lists`
with the identity embedding of the atom type. The required read
equation is definitionally true because the abstract answer is
(Fcirc P). Its conclusion is a physical `Catalog l I F M`
whose root order starts with the model's prescribed root prefix.
The prefix can be stated directly using `U.rootSlot w) by the raw
list equality. All of these conclusions use the same completed hash
and the same catalogue.

Only nondraw packets are assigned here. A root offer can use the
fallback, or a separate root assignment whose packet keys are
proved disjoint from the scheduled nondraw packets. For a synthetic
fallback that assigns offer words by the distinct root keys, the
nondraw completion still has the same raw lists and the same root
order, since the proof of raw list equality applies to any fallback.

The transfer to the original physical run remains pointwise.
A completed packet at a physical consumed rank has the correct
answer when the native decoder and the bottom-up model name the
same packet at that rank. Then ordinal exchange supplies equality.
Packets outside the schedule agree with the fallback by definition.
