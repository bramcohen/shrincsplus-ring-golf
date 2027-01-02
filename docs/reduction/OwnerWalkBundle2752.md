# RL-31. Bundle owner walk

At bundle 4c3cd3696 work in Alias29.U2752.LogCap.OwnerWalk.

```lean
theorem installed_offer_edge : OfferEdge
theorem installed_owner_walk : ∀ h x, Reserve.WalkAtTop h x
theorem installed_walk_termination : images2752.Termination
```

Use the rebased offer of Cedar 13595b5757213f4799b2fc0d697d09f60a2c7d58.
Its live invariant is LivePlus from SignLogCapWalkInit2752. That file
is identical at this bundle and the earlier Cedar tip. The fixed-start
port 0b9e38271a has a different physical invariant and is not used.

Expand OfferEdge. Instantiate edge_atOffer_paid_and_empty at its entry,
account, step, cursor and budget, passing the table and both degree
bounds along with physical, retained, register, cut and budget facts.
On an empty offer the live continuation keeps the old entry. On a paid
resume the callback preservation lemmas transport the menu and cache,
so that the endpoint is the next existential entry. The table and degree
facts transport to it as well. The return predicate keeps the original
signing data in both branches.

Thus progress_plus handles the only branch that may change entry.
Every other edge embeds its fixed entry in LivePlus by lift_edge.
The starting entry and its budget come from live_at_initial_and_budget_hook.
Apply walk_with_initial and then Reserve.termination_of_walk with
KeygenTie.keyEvidence. No reader, fee estimate, or remaining tree-edge
premise occurs in these three statements.

As a corollary apply images2752_certificate_of_live to its live estimates,
reader, source and pair assumptions and installed_offer_edge. Only the
offer assumption disappears from that certificate.
