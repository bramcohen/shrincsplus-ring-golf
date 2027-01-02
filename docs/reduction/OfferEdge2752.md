# Closing the owner walk offer input

The supplier on bundle a9115b5168 is
SignLogCapWalkEdgeOffer2752.edge_atOffer_paid_and_empty. This is
Cedar's implementation of CERT.8.2.4.6. The alternate RL-01 work
was released on #629. Main c236f8d965 does not have the assembly
modules, so the accompanying source change targets the bundle.

## Argument

Unfold OfferEdge. Keep the initial states z and tree, hash, mark,
history, indices and place fixed. Instantiate the supplier's t₀
with entry, q with h and e with cursor. Pass the menu table, degree
bound, physical invariant, retained invariant, offer registers, cut
and budget witness in order. Its conclusion has the required
Returned predicate and LivePlus continuation. In particular, entry
is absent from the continuation parameters. The next entry is
existential in LivePlus and need not equal the old entry.

The zero-count branch lifts a continued live state with the original
entry and table witnesses. The paid branch transports the table
and degree bounds to the resumed entry. Both branches retain the
fixed start. This is why the supplier can be used at every offer,
including after a previous resume.

Use this proof with live_at_initial_and_budget_hook in
walk_at_top_of_edges. Pass the resulting universal WalkAtTop directly
to certificate_of_final_rows. No assumptions about the other leaf
proofs are needed to establish the walk itself.

## Boundary

The measured change to the reduced theorem's signature is removal
of one named input, counted by comparing the binders. The sheet,
segments, setup, skip, fresh, replay, reader, sources and pair
premises remain inputs. The certificate is still conditional.
Elaboration of the supplier and assembly on the bundle is a gap.
