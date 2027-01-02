# Close the physical lower launch and project the exact owner arrival

Let `x : Paid` and `launch : Launch x d w` be a real launch, and put
`T := (program x.v).S x.r x.a`. Each lower tier already has a physical
report theorem. Given `incoming x d w l y u`, obtain its entry by
`entryOfIncoming launch`. At that entry, `entryProduct launch entry`
uses the installed record bounds. Apply `lowerBodyFromReport` to the two
proofs. The result includes the exact `treeRun` comparison, the original
failure counts, and `BankFrom x.old` at its endpoint. This closes the
lower supplier independently of the old owner search imports.

The three successful comparisons give their next-state facts by
`Issue.Pass.transfer` in order HT2, HT1, HT0, at the actual deterministic
states obtained from `treeRun`. The proof of `launchVisitFromParts`
already constructs their last consequence. Export it with the existing
comparison and failure bank proof:

```lean
let u := (treeRun x.h w .ht2).1
let v := (treeRun x.h u .ht1).1
let z := (treeRun x.h v .ht0).1
∀ (h3 : (T.r3 x.h x.p).2.1 = true)
  (h2 : (T.r2 x.h x.p).2.1 = true)
  (h1 : (T.r1 x.h x.p).2.1 = true),
  nextReady x d w .ht0 (T.r1 x.h x.p).2.2 z
```

The published theorem `launchVisitFromParts` keeps its statement by
projecting the comparisons and failure bank from this stronger result.
The ready-state proof is used only if all three lower outcomes pass.

An owner supplier on each `nextReady x d w .ht0 y u` provides the
original finished comparison, the success-bound consequence, the miss
consequence with counts and `BankFrom x.old`, and on an owner hit:

```lean
∃ i, CapIssue.Arrived u x.h i ∧
  CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i
```

The two owner consequences are exactly the two projections of
`ownerResultsOfPair` on the same physical pair. No additional owner
path equality is needed since both consequences concern the supplied
physical input state `u` and the identical oracle program.

To close the success field of `PaidLaunchWitness`, the outcome
`T.outcome x.h x.p = .inr ()` forces the three lower Booleans to be
true and the owner result to be `some ()`. This follows by unfolding
`Stages.outcome` and excluding the four miss branches. The owner
readiness above obtains the supplier's arrival and selection at the
actual node. The existing `arrivedRun x.h w .first` arrives at the last
lower state `z`. Compose its arrival with the owner's arrival and then
`CapIssue.selected_path` at the selected endpoint, using reflexive
arrival there. The other three fields of `PaidLaunchWitness` are the
stopped visit's reached, compared and bank fields.

This construction yields `OpenPaidLaunch` once the owner supplier is
provided for every real launch and ready state. The legacy supplier can
use the existing `firstSeeksWithRows`, `Live.pairedSeeksHit`, and
`ownerResultsOfPair`. A narrower supplier can replace these without
changing the installed program, the exact output, or any count bound.
