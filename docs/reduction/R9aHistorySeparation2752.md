# Pairwise disjoint failure addresses in an established history

In Alias29.U2752.SignerLog.Reader.Replay define

    def apart (u v : Place × Stage) : Prop :=
      ∀ r, addrEq u.2 r u.1 → addrEq v.2 r v.1 → False

For a fixed table, the invariant is

    theorem establishedApart
        (rows : EstablishedPhys s mark (visit sk m) n fs x) :
        fs.Pairwise apart

This does not require a successful top, or even a ticket for the
hypothetical common place r. It concerns the full address classes,
including all points on which the selector might be undefined.

Let (p,f) be the newest failure and (q,g) an older one. Each has
a visit witnessing its stage at the same table, by the definition
of EstablishedPhys and induction on list membership. The newest
selection says p is outside the address class of (q,g).

Assume r belongs to both address classes. They fix suffixes of
lengths one, two, three or four. If g fixes at most as many
coordinates as f, projecting the equalities gives addrEq g p q,
contrary to selection. Otherwise f is an upper stage and
addrEq f q p. Apply upperSharedFailure to the newest failure, using
the salt and digest of the older record. The same older evaluation
must return f and g, forcing f = g. At that stage the two equalities
again give addrEq g p q, a contradiction.

The empty list satisfies the invariant. The argument above proves
the head is apart from every member of the tail, and the induction
hypothesis gives pairwise separation in the tail. It follows that
any excluded place has a unique covering record and no two
positions in the list can cover the same place. With successful top
and a picked place, sharedFailure also gives the exact replay at
that unique record's stage, since EstablishedPhys retains each
original pick through selectPhys_some.

The common table is essential here. This argument does not compare
arbitrary records collected on independently changed tables.
