# Preserve the stored descent through the owner induction

The input state in Origins.history is existential. A log obtained
independently for a first seek cannot simply be substituted at that
state. Carry the log in the same package as the ordinary rows, using
the following additional field of OrdinaryRows x a.

```lean
logged : ∃ d w y u z b, Front x d w y u z a b ∧ Launch x d w ∧
  StoredLog x.h x.p z a
```

The sole construction of ordinary rows applies Recorded.rows at
firstSeeksWithRows, immediately after firstSeeksLogged. Give
Recorded.rows this additional argument and use the existing front,
launch and log. Every transfer of Origins.history keeps the original
input state and its ordinary rows, so there is no new induction case.
Project logged from the ordinary rows of the retained snapshot.

Separately, for that same paid invocation x, apply ReturnedOffer.keptHead
to obtain a retained signature with its own machine indices. Store
the existential Retained alongside OrdinaryRows in Snapshot.Realized.
These indices may differ from the log indices. Snapshot.ofStored
uses the same x, and does not identify the two sets of indices.
