# Canonical list certificate for a recorded prefix

Assume Trace z h tag V i j fs. For a candidate list L of paid records
define a local condition, with the same parameters as in
SignLogRecordedEarliest2752.

```lean
def Canonical (z : MachineState) (h : Hash) (tag : Mark)
    (fs : History Place) (L : Records) : Prop :=
  L.map Prod.snd = fs ∧
  ∀ e ∈ L, pick tag (answer z h e.1) = some e.2.1 ∧
    ∀ u < e.1, pick tag (answer z h u) ≠ some e.2.1

theorem Trace.ledger_iff (tr : Trace z h tag V i j fs) :
    Ledger z h tag V i j fs L ↔ Canonical z h tag fs L
```

## Proof

The forward direction follows from entries, source and Ledger.first.
For the reverse direction take M from Trace.ledger. It is canonical by
the forward direction. At corresponding positions in L and M, the places
and stages agree by equality of the projected lists. The indices each
pick this place and each is minimal. Thus they agree by antisymmetry.
Induct on the lists to obtain L = M, then transfer the ledger of M.

Consequently a single canonical list can be used for every realization
of the same failed prefix with the same raw pick function. In particular
for two programs V and V' and two endpoints i and i' with the same fs
and j, the two Trace hypotheses imply

```lean
Ledger z h tag V i j fs L ↔ Ledger z h tag V' i' j fs L
```

This conclusion allows extra skips between the final payment and either
endpoint. It gives no relation on states reached by the two programs.

## Necessary hypotheses

Consider an abstract two-ticket scan. Both raw picks are p and both
callbacks would return the same failure stage f. Every address
relation is reflexive.

* After paying ticket 0 the scan skips ticket 1. With fs = [(p,f)],
  the list [(1,p,f)] satisfies the projection, length, bounds, order
  and source conditions. It violates the ledger past condition. Take
  the plan retaining nothing and paying only at 1. Ticket 0 is neither
  paid nor covered by an earlier payment.
* If the Trace hypothesis is dropped, take fs = [(p,f),(p,f)] and the
  list [(1,p,f),(0,p,f)]. Both tickets are now paid. For any matching
  plan paying those indices each ticket satisfies Missed by the direct
  payment clause, and every entry has a source. This is a Ledger, but
  1 is not the earliest raw pick of p. The second occurrence violates
  the one-sided invariant.

These examples are at the abstract stream level and make no claim
that a particular pair of machine hash answers occurs.
