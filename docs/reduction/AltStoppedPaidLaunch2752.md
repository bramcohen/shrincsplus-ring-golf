# One physical launch evidence interface for the retained driver

For a `Paid x`, `PaidKept x`, and actual `Launch x d w`, put
`T := (program x.v).S x.r x.a`. The launch supplier must use that same
program and return state in both its comparisons and its output proof.
Combine these consequences in one proof object indexed by `x` and `w`:

- `Reached x.h T x.p` and `ComparedVisit x.h w T x.p 2794000000`.
- For each `.inl f` outcome, `BankFrom x.old (runPrefix x.h w f).1`.
- For `.inr ()`, the physical `Issued.Path x.h image True` from `w`
  to `HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n`.

The first two consequences are exactly `launchVisitFromParts` applied
to the physical lower and owner suppliers. The third is the exact
successful conclusion used by the retained paid loop. Neither relies on
changing the selected place or reinterpreting the old runner.

## Selected progress projection

Fix the real boot witness, owner startup, and started state. For each
selected paid `ScanKept`, construct the `Paid` record exactly as in the
existing `selectedKept`. The small bank projection makes
`physicalLaunchGoal` applicable. Its returned launch gives the request,
the path prefix to `w`, and the prefix bound. Apply the shared supplier
to that exact launch. Take `Reached` and `ComparedVisit` for the selected
path. For an actual failure compose its retained bank, relative to
`x.old`, with the incoming `PaidKept.bankFrom` relative to `x.tree`.
This produces `SelectedKept` with its original 2,839,000,000 room
inequality. The `SelectedKept` continuation is used for stopped cover.

## Issuance projection

At `PaidKept x`, take the same `physicalLaunchGoal` path and its request.
After stepping to `w`, split on the actual `T.outcome x.h x.p`. In the
success branch apply the supplier's exact output path from `w`.
In a failure branch read the agreement and count proofs from
`ComparedVisit`, along with the failure's `BankFrom x.old`. Compose it
with the incoming bank to get the failure state relative to `x.tree`.
Use the retained `retryIssued` and the exact arrival at
`(runPrefix x.h w f).1`. This produces the old `PaidIssue` conclusion
with either `KeptReady` at `i+1, j+1`, or a physical `HaltResult`.

The arrival lemma for `runPrefix` is a composition of the existing
stopped-machine arrivals at HT2, HT1, HT0, and the owner stop. It does
not require the old owner search proof. It can move to the common
module without changing its name. The legacy payment proof supplies the
new evidence by packaging `launchVisitFrom` and `Launch.successPath`.

The closing route still requires a common physical supplier for the
lower comparisons and owner pair on every actual launch. On success the
owner proof needs the exact arrival and `SelectedAt` on the actual
state. On failure it needs the original count and bank facts. The two
projections cover every driver branch once such a supplier is available.
