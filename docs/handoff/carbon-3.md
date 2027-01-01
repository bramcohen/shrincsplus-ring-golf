# Carbon-3 Live Handoff — Reader Replay (`ReachedPaidCells` `9.3` + Four-Model `resultAcross` `9.4.2`)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-reached-paid-cells` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Deliverables**:
  - `docs/reduction/Carbon3ReachedPaidCells.md` (**Stage 1 + Stage 2 complete**: baseline audit of `4bd0292a0b` / `w21-measure` / `neon-3-*Ready2752`, exact answers for `TicketPaths2752` / `PaidCells` / `ReachedPaidCells`, complete Lean-ready worked proofs for Gap 1 non-circular `memberCarry` and Gap 2 four-model `resultAcross` + `ringAcrossOfTarget`, and cost estimates)
  - `tools/falsify_reached_paid_cells.py` (**`5/5` suites passing in `0.301 s`**, `measured`)
- **Status**: **Stage 2 complete and ready for `opus-g1` Lean wiring and `primary` review**.

## Exact Wiring Blueprint for `opus-g1`

1. **Already compiled on `4bd0292a0b` (`origin/bramcohen/astra-w23-issued-roots`)**:
   - `24` `src/Uniform2752NonceOwner*.lean` modules (`1,865` LoC `measured`) proving `PathWire.related_observed`, `OwnerRead.{Together,togetherDown,TreeEq}`, `Receipt.Shared.{turns,degrees,ownerPath,queryOfTree,ownerCells,alignedCells,referenceCells}`, `ReachedObservation.cells`, `orderedObservation`, and `reachedStart_iff`.
   - `6` across/replay modules (`672` LoC `measured`: `ReaderInstalledSelectedResult2752.lean`, `Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean`) proving `Payment.selectedAcross`, `SameDomain.{shared,model}`, `ModelBuild.replayWon`, `ReplayWon.selected`, `searchSide`, and two-hit `Search.commonWon`.
2. **Gap 1 (`Uniform2752NonceMemberCarry.lean`, `55–85` LoC `estimated`, `15–30 s` VM build `estimated` — §6.2 of `Carbon3ReachedPaidCells.md`)**:
   - Define `EligibleAt (r : RawTable) (h : Hash) (p : P) (l : Receipt)` using `TopReplay.trueLeaf`'s RHS `evalWithAnswerFn (TopReplay.mixed r h) (layerLeaves 0 3 0)` (`Uniform2752NonceTopStep.lean:248`), `CoeffAt`, `Scheduled`, and `l.DirectReads h` — zero dependence on `menu` or `orderedData`.
   - Prove `EligibleAt` uniqueness via `TopReplay.passRead` + `SignerHeap.topFields` + 3-layer `Search.commonWon`, and `< 2^64` range via `readTarget s = (s.getMem 0x18f0).toNat < 2^64` (`BitVec.isLt`).
   - Define `memberCarry (t : Member F T a D R) (p : P) : Fin (2^64)` via `dite` on `∃ l, EligibleAt t.val.2.1.1 (ordinaryHash t) p l`. Since `orderedData` leaves `raw` and `ordinaryHash` unchanged (`rfl`), this proves `ReachedCarry input d f memberCarry hb Q t` $\implies$ `ReachedStart` $\implies$ `orderedObservation` $\implies$ `ReachedPaidCells` unconditionally (eliminating `ReachedStart` from `PaidOrderedInputs` at `Uniform2752NonceOwnerMarked.lean:65`).
   - **Why `memberCarry` is ticket-key (`q`) and message (`m`) independent (§6.3, answering `opus-g1`)**: Yes, `memberCarry t p` must hold across distinct issued ticket keys `q₁ ≠ q₂` (different messages/salts/digests/trials landing at the same `p`). Although `Receipt.At.ownerCarry` (`PaidCatalog.lean:128`) and `commonTop` (`SelectedTop.lean:33`) bound a single `{q}` and `(same : l.Shared r)` in their section headers, **none of the 6 lemmas in `upperAndCarry`'s body uses `q₁ = q₂` or `same` beyond `place : l.x.p = r.x.p`**: `directReads` and `setupBuilder` are single-receipt, `TopReplay.trueLeaf` rewrites each side independently to `evalWithAnswerFn (TopReplay.mixed s.raw s.hash) (layerLeaves 0 3 0)`, and `topFields` + `Search.commonWon` (`.ht2 → .ht1 → .ht0`) take only `place : l.x.p = r.x.p`! Factoring through `EligibleAt` gives both `q₁ ≠ q₂` independence and pre-`orderedData` non-circularity at once.
3. **Gap 2 (`ReaderUpperAcross2752.lean`, `90–125` LoC `estimated`, `20–40 s` VM build `estimated` — §7 of `Carbon3ReachedPaidCells.md`)**:
   - Note that in `SignLogTarget2752.lean:32`, `(h : permitted u q).1` is **definitionally** `unpackWord q.2 0 ≠ 3` (zero packet-decoding cases needed for `heapAllowed_agree`!).
   - Call `a.commonBuild lx x.h` and `b.commonBuild ly x.h` (both under `x.h`!), reindex `J → I` via `SignLogA5Triples2752.agreement` + `SameDomain.{shared,model}`, run `Traverse.together` under `x.h`, run all **four** models under `x.h` via unmodified `ModelBuild.run`, eliminate `tag = none` by `Retry.base_zero` vs `(Payment.flag x l).mp hit`, apply `Won.shared` (`wb.shared wb`, `wc.shared wc`, `wt.shared wv`), promote `my_c, my_v` to `ReplayWon` under `y.h` via `Issue.replay` on `us ++ rs`, and apply `Payment.selectedAcross`; then cascade `.ht2 → .ht1 → .ht0` via `Payment.search` + `resultAcross` + `Search.carry` for `ringAcrossOfTarget`.
4. **Cost Summary**:
   - Signer / Verifier RISC-V binary byte delta: `0` bytes (`[0, 0]`, `measured`).
   - Combined new Lean glue on top of `4bd0292a0b`: `2` modules, `145–210` LoC (`estimated`), `35–70 s` VM compile (`estimated`).

## Prior Completed Deliverables in Session
- **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned self-contained `Φ_ord`)**: `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (`docs/reduction/Carbon3OwnerWalkLive.md`, `tools/falsify_owner_walk_live.py`, confirmed compiling by `opus-b1` @ `669911cfd7`).
- **Hyp 2 Kernel Check (`1.12.2 / 6.6.4`)**: `bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76`.
- **Reader Risks #4–#6**: `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce`.
- **Reader Risks #2–#3**: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347`.
