# Shared owner-launch evidence for stopped retry and issuance

Fix an installed `Paid x`, a `Launch x d w`, and the actual HT0
handoff `nextReady x d w .ht0 y u`. A banked scan gives `PaidKept x`.
The stopped driver needs the owner comparison plus the failed branch's
counts and retained bank. Issuance needs a real arrival and `SelectedAt`
for the successful branch. Both can consume the same prefixed pair
certificate. Keep the original return view and its records as inputs to
the successful branch.

## Exact interface

The pair supplier at the owner front `f : Front x d w y u z a b`
should return

```lean
pairBudgetFor (Live.SuccessAt x a b) x.h x.p a b
  666311421 (CYCLE_LIMIT - 33688580)
```

This is the type of `Live.pairedSeeksHit f rows launch init`. It covers the
executed pair on the same states `a` and `b`. In a successful branch
`Live.SuccessAt` gives `Typed` and `Live.Hit` on that state. The failed
branch has the two `RetryCut` witnesses and the left stack, frame,
count, and retained-bank conditions. The paid scan's `BankFrom x.tree x.old`
must remain available when the selected records are opened.

## One prefixed pair, two results

Obtain the left prefix and the permitted right run from `f.left` and
`f.permittedRun`. Compose the latter with `f.jump` and apply
`pairBudgetFor.prepend` with `f.lower`, `f.counts` and `f.kept`. This is
the arithmetic used in `Launch.ownerSelected`. It gives the stronger
pair certificate from `z` and `model x y` with allowances 700,000,000
and `CYCLE_LIMIT`.

The shape of `pairBudgetFor` makes the success predicate monotone. Hold
the same two endpoints, lengths, prefixes and cost witnesses. In the
success branch apply `Live.SuccessAt`'s first projection to obtain
`Typed`. In the retry branch carry the existing retry tuple verbatim.
Pass the resulting `pairBudget` into `ownerBodyFromPair` with `f.pre`,
`f.frame`, `f.table`, and `f.topBank`. This yields the exact
`ownerBodyFromSeeks` conclusions, including `HasCounts` and
`BankFrom x.old` for an owner miss at the old allowance.

For the issuance projection assume the program's owner outcome is
`some ()` and inspect the stronger pair. In its successful case append
the actual left prefix to `f.pre` and apply `CapIssue.arrived_of_prefix`.
Apply `Live.Hit.selected` using that same hit, front, launch, ready state
and paid bank. This gives

```lean
∃ i, CapIssue.Arrived u x.h i ∧
  CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i
```

In the retry case, the right `RetryCut` reaches `ownerCut`. Compose its
path with the right prefix and apply `Issue.owner_result` with the
stored bound. The terminal PC satisfies `log_not_issued`, contradicting
`Issue.owner_issue` from the assumed outcome. This is the same
deterministic exclusion in `Launch.ownerSelected`.

## Scope of the extraction

`Live.pairedSeeks` already projects `Live.pairedSeeksHit`. The useful
boundary is therefore the stronger pair provider, exposed once to the
comparison and issuance consumers. The success evidence must carry the
actual `OwnerView` records through `keptHead`, `writeTable` and
`CreationTable.selected`. The generic `Typed` projection alone has no
`Live.Hit` or selected-row witness.

This argument factors existing proofs with unchanged cost and progress
limits. A packed saving still depends on replacing the large provider
imports. In particular, retaining `OwnerView.rowsStart` as supplied by
`ReaderMenuStart2752` retains its original path to physical row and cache
evidence. Accounting for that path is separate from factoring the owner
result.
