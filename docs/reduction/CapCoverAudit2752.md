# What the capped cover producers assume at 2,752

Scope: `BootPaths.actualCover` and `RootPaths.actualCover`
(`SignLogIndexedCover2752`) on `bramcohen/w10-logcap-owner`
(e94fbc8b42), and what they rest on: `SignLogIndexedBoot2752`,
`SignLogIndexedRoot2752`, `SignLogIndexedStopped2752`,
`SignLogIndexedFuel2752`, `SignLogIndexedChoice2752`,
`SignLogIndexedPaths2752`, `SignLogIndexedScan2752` and
`SignLogTargetMatch2752`. I read the statements and checked them
against `cap_tail_lt` (`SignLogCapTail2752`). This follows up
`CapRowsAudit2752.md` §2. Each section below is one finding.

## 1. The visit is the same one, but no `CapStageModel` exists for it

Both covers are stated at `SignerLog.Scan.TargetStages.visit`, which
is `(model sk m).visit`, with `compose : visit = (S sk m).compose`
proved by `rfl`. `cap_tail_lt` needs `CapStageModel sub visit S sk m`
at the same `visit`. No branch I searched constructs one. The w10,
w8, w9 and carbon-a1 cap branches mention `CapStageModel` only in
`SignLogCapTail2752`.

Every field has a proof already, under the pre-cap names:

| `CapStageModel` field | existing proof |
|---|---|
| `loaded` | `tailLoaded` |
| `compose` | `TargetStages.compose` (`rfl`) |
| `guarded` | `TargetStages.guarded`, as `LogPrefix.Guarded guardAt` |
| `replay` | `TargetStages.replay` (`SignLogTargetReplay2752`), at `LogRows.C`/`LogRows.R` |

`LogPrefix.Guarded` and `LogCapTail.Guarded` have the same four
fields. The two `guardAt`, `addr`, `C` and `R` have the same bodies
but are different constants. So a glue module needs field copies,
plus `rfl` or `Iff.rfl` equalities between the duplicated
definitions. Until it exists, `cap_tail_lt` cannot be applied at the
visit that the covers use.

`guarded` also settles `CapRowsAudit2752.md` §4. `segment` wraps each
stage in `restrict (permitted u)`, so `Guarded` holds by construction.
The image question moves to `Reached` (§3 below).

## 2. Skips and selection are supplied; paid visits are the open input

`IndexedFront.stops` reduces the cover to `PaidProgress`. That is
`issue_fuel`, an induction over the model loop `Issues`.

* **Skip and selection agreement are proved.** `ScanAt.edge` shows
  that at every scan state the machine skips exactly when
  `selectPhys mark fs a = none`, reaching the next `ScanAt` within
  471 cycles. Otherwise it reaches `Paying` within 471 cycles.
  This has no hypotheses beyond `ScanAt`.
* **Paid visits are the premise `PaidProgress`.** For each scan state
  with a hit and a `Paying` step to `t`, there are two cases.
  * If the model outcome is `.inr`, the machine succeeds from `t`
    within 2,839,000,000 cycles.
  * If the model outcome is `.inl f` and `Active (i+1) (j+1)` holds,
    the machine reaches `ScanAt` with history `(p,f)::fs` at
    `(i+1, j+1)` within the same budget.

  That is exactly agreement up to success. Failures must match stage
  by stage, and the history must record the model's failing stage `f`.

## 3. Nothing supplies `AtRequest`, which is where agreement lives

`SelectedPaths.paid` gives `PaidProgress`. `AtRequest.selected` gives
`SelectedPaths` from `ScanAt.launch`, which is proved and goes from
`Paying` to the HT2 `Request` state `w` within 5,833 steps and 6,058
cycles, together with `AtRequest`. `AtRequest` has no producer on any
branch I searched. For every paid visit at `w` it asks for:

1. `Reached h T p` with `T = (program v).S salt a`. Each stage that
   the model reaches makes only `permitted (addr k p)` queries
   (`Clean`). With `Started`, this equates the restricted target
   stages with the unrestricted program (`Started.visit_eq`).
2. `ComparedVisit h w T p 2794000000`:
   * Model success means the machine `Succeeds` from `w` within
     2,794,000,000 cycles.
   * `Agreement`: when the model fails at stage `f`, the machine
     reaches `failurePC f` within budget, with `RetryFrame` and the
     region memory kept (`Ends`).
   * `HasCounts` holds on that failure prefix.

The model runs the stage programs from the startup state `v`. The
machine runs from `w`, after scanning and earlier paid visits. So
`AtRequest` includes the claim that every location the stages read
holds the same value at `w` as at `v`. `Request` fixes some of that
(`extra`, `fields`, `table`, `coords`, `keep`). Nothing yet shows
that this covers every location the stage programs read.

## 4. Boot frames have no producer either

`BootPaths` asks, for every `h` with `root = some p`, for a
`BootFrame` at the boot stop, a boot run of at most 4,416,150,000 − 33
steps, `common` boot queries, and `Started → PaidProgress`.
`RootPaths` asks for `IndexedFront ∧ Started ∧ SelectedPaths`.
`indexed_start` gives `IndexedFront` from the boot facts. No branch I
searched produces the capped `LogCap.BootFrame`. `SignLogBootCover2752`
on `bramcohen/w10-boot-cover` produces the uncapped `BootFrame` with
an `inv` argument, a different structure.

## 5. The cycle budget is inside the cover; correction to the earlier note

`issue_fuel` gives `Succeeds` within
`reserve i j = 471 (2^25 − i) + 2839000000 (15 − j)`.
`reserve_room` proves by `decide` that
`4416150000 + reserve 0 0 = 62,805,287,472 ≤ 2^36`, which leaves
5,914,189,264 cycles to spare. So these producers do not need the
universal `Termination` field. On the paths they cover they carry
their own cycle bound. `CapRowsAudit2752.md` §3 said that
`CapActualCover` needs `Termination` as an input; this route does
not. `Termination` is still a separate certificate field for all
tapes.

## 6. The legacy 26 in `Request` is harmless

`AtRequest` and `SelectedPaths` pass `26 - (j+1)` to `Request`. The
underlying `Pending.paid` states `paid + b = 26`, so it only says the
paid count is `j+1`. On the capped machine `j + 1 ≤ 15 < 26`, so the
equation can hold. Renaming it to the 15-slot form would be clearer,
but nothing depends on the constant.

## Open items

* A glue module building `CapStageModel` at `TargetStages.visit` from
  the four existing proofs (§1). It is small and mechanical.
* `AtRequest` (§3). This is the model–machine agreement for paid
  visits, including the memory identity between `v` and `w`.
* The capped `BootFrame` for every hash (§4).
