# Carbon-3 Live Handoff — Reader Replay (`ReachedPaidCells` `9.3` + Four-Model `resultAcross` `9.4.2`)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-reached-paid-cells` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Primary Spec**: `docs/reduction/Carbon3ReachedPaidCells.md`
- **Status**: **Stage 1 pushed** (Approach, `4bd0292a0b` / `w21-measure` / `neon-3-*Ready2752` baseline audit, exact `R` / `TreeEq` / `PaidCells` + non-circular `memberCarry` closure for `9.3`, streamlined 4-model `resultAcross` / `ringAcrossOfTarget` via unmodified `ModelBuild.run` under `x.h` + single `Issue.replay` for `9.4.2`, and cost estimates). **Stage 2** (worked paper proofs + `tools/falsify_reached_paid_cells.py`) in progress next.

## Key Stage 1 Takeaways for `primary`, `opus-g1`, and `neon-2`

1. **90%+ of `9.3` and `9.4.2` already compiles on `4bd0292a0b` (`origin/bramcohen/astra-w23-issued-roots`)**:
   - **Part (1) (`9.3` `ReachedPaidCells`)**: All 24 `src/Uniform2752NonceOwner*.lean` files already compile on `4bd0292a0b` (`OwnerPaths.Together` + `togetherDown` + `PathWire.related_observed`, `OwnerTree.TreeEq`, `OwnerObserved.ownerPath`, `OwnerJoin.queryOfTree`, `OwnerTurns.{turns,degrees}`, `OwnerCommon.commonNode` via `nodeHigh < 2` & `limbsUnique`, `OwnerPicks.MenuMatch.{half,quarter}`, `OwnerCells.ownerCells`, `OwnerActive.ReachedObservation.cells`, `OwnerOrdered.orderedObservation`, `OwnerStart.reachedStart_iff`).
   - **Exact remaining Gap 1 (`55–85` LoC, `estimated`)**: Eliminate `ReachedStart` from `PaidOrderedInputs` (`OwnerMarked.lean:65`) by defining menu-independent `memberCarry d t p : Fin (2^64)` via classical choice over `EligibleAt (memberRaw d t) (ordinaryHash t) p l` (since `orderedData` leaves `raw` and `ordinaryHash` unchanged and `Receipt.At.upperAndCarry` uses zero `menu.active` or ticket-identity premises!). That proves `ReachedCarry` $\implies$ `ReachedStart` $\implies$ `ReachedObservation` $\implies$ `ReachedPaidCells` unconditionally.
   - **Part (2) (`9.4.2` `resultAcross` & `ringAcrossOfTarget`)**: `ReaderInstalledSelectedResult2752.selectedAcross` (`:45`), `Uniform2752NonceReplayWon.lean`, and two-hit `Search.commonWon` (`Uniform2752NoncePhysicalPair.lean:66`) already compile on `4bd0292a0b`.
   - **Exact remaining Gap 2 (`95–135` LoC, `estimated`)**: For one-hit same-key off-tag-3 `resultAcross`, call `b.commonBuild ly x.h` (since `Entry.commonBuild` accepts **any** `h : Hash`!), reindex `J → I` via `SignLogA5Triples2752.agreement` + `SameDomain.model`, run all **four** models under `x.h` via unmodified `ModelBuild.run`, rule out `tag = none` by `Retry.base_zero` vs `hit`, apply `Won.shared` (twice self on bases, once joint on chosen at `x.p`), replay the two right runs from `x.h` to `y.h` in one `Issue.replay` step on `us ++ rs` (using `heapAllowed → permitted → unpackWord q.2 0 ≠ 3`), and finish with `Payment.selectedAcross`; then cascade `.ht2 → .ht1 → .ht0` for `ringAcrossOfTarget`.
2. **Binary byte delta**: `0` bytes (`[0, 0]`, `measured`). **New Lean delta**: `2` modules, `150–220` LoC (`estimated`), `35–70 s` VM build (`estimated`).

## Prior Completed Deliverables in Session
- **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned self-contained `Φ_ord`)**: `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (`docs/reduction/Carbon3OwnerWalkLive.md`, `tools/falsify_owner_walk_live.py`, confirmed compiling by `opus-b1` @ `669911cfd7`).
- **Hyp 2 Kernel Check (`1.12.2 / 6.6.4`)**: `bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76`.
- **Reader Risks #4–#6**: `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce`.
- **Reader Risks #2–#3**: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347`.
