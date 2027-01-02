# Compose the stopped signer's retained visit

Work at the shared signer source pin
`b3f589989ca68a78ae6d4afb5d27879095531070`.
The same installed visit outcome drives both the success proof
and the retry invariant. The aim is to expose the composition
in `launchVisitFrom` independently of its specific lower and
owner execution proofs.

Fix the same `x : Paid` and machine states `d` and `w`.
Write `T = (program x.v).S x.r x.a`. At every
`incoming x d w l y u`, the lower supplier must give all
four conclusions of the old `lowerBodyBank`.

- Its isolated run finishes with the allowed queries.
- Its comparison is at the exact machine state `u`, target `y`,
  and next-ready relation `nextReady x d w l`.
- The first projection of `treeRun x.h u l` has `HasCounts`.
- The same projection satisfies `BankFrom x.old`.

The owner supplier takes `nextReady x d w .ht0 y u`
and gives the three conclusions of `ownerBodyBank`.
The isolated owner run finishes with the permitted queries.
A successful model result gives
`Succeeds image x.h u (700000359+1)`. If the model returns
none, the exact `haltRun x.h u` gives the bounded `Miss`,
`HasCounts`, and `BankFrom x.old`. The supplier may close
over the original `Launch x d w` and startup bank. There
is no additional bank equality assumption at the handoff.

## Follow the same branch in both proofs

Let `u`, `v`, and `z` be the first projections of the
consecutive HT2, HT1, and HT0 runs beginning at `w`.
Use the HT2 lower supplier at target zero with the defining
`incoming` witness. When its model flag is true,
`Issue.Pass.transfer` gives the next-ready witness at `u)
with the returned target. Apply the HT1 supplier under this
witness. Use its true flag to move to HT0 at `v`, then move
from HT0 to the owner at `z` only if the third flag is true.

These are also the hypotheses of the four `Reached` fields.
Apply `goodFinish` to the isolated execution in each reached
case. For the three lower fields, `Issue.clean_tree` handles
the pure tree wrapper. In the owner field the pure return
contributes an empty call list.

Apply `choice_pair` at the same three next-ready relations.
The four allowances and wrapper cost sum to
721000000 + 698000567 + 674000346 + 700000359 + 45
= 2793001317, within 2794000000. It gives the successful
comparison and the agreement. For any failed outcome,
`of_stages` dispatches to the first failed lower stage or
to the failing owner. The selected supplier at that state
gives both `HasCounts` and `BankFrom x.old` on the exact
`runPrefix` state. Put the count proof in `ComparedVisit`
and keep the bank proof for the retry consumer. When the scan
is based at `tree`, compose its retained equality from
`tree` to `x.old` with this last equality at the actual failed
prefix.

Thus the composition returns the existing conclusion:

```lean
Reached x.h T x.p ∧ ComparedVisit x.h w T x.p 2794000000 ∧
  ∀ f, T.outcome x.h x.p = .inl f → BankFrom x.old (runPrefix x.h w f).1
```

The existing lower and owner proofs instantiate these inputs
definitionally. A replacement signer still needs independent
physical suppliers for them. This factoring only gives the
common logical composition and carries the same retained state
into the proof of the stopped event.
