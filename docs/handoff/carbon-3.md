# Carbon-3 Live Handoff — Reader Replay (`ReachedPaidCells` `9.3` + Four-Model `resultAcross` `9.4.2`)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-reached-paid-cells` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Deliverables**:
  - `docs/reduction/Carbon3ReachedPaidCells.md` (**Stage 1 + Stage 2 + §8 `offerCarry` complete**, approved by `primary` for `opus-g1` Lean wiring)
  - `tools/falsify_reached_paid_cells.py` (**`6/6` suites passing in `0.399 s`**, `measured`)
  - `docs/reduction/Carbon3HTRootHeadroom785.md` (**Short audit note for `primary` / `neon-1` / `neon-3` on `7.8.5.5.1` & `7.8.5.5.10.12`**: confirms `ht_root_ideal_bound` in `SignLogCapMomentHTPrice2752.lean` **must** expose the `(2^40 + 1) / S` headroom via `b ≤ htResidueDensity := (1 + 1 / 2^110) ^ (1023 * 21976)`, with exact `ht_root_density_bound` / `ht{0,1,2}_{root,salt_step}_density_bound` signatures and 6-line `one_add_pow_le_two_mul` proof)
- **Status**: **Stage 2 complete and ready for `opus-g1` Lean wiring and `primary` review**.

## Exact Wiring Blueprint for `opus-g1`

1. **Already compiled on `4bd0292a0b` (`origin/bramcohen/astra-w23-issued-roots`)**:
   - `24` `src/Uniform2752NonceOwner*.lean` modules (`1,865` LoC `measured`) proving `PathWire.related_observed`, `OwnerRead.{Together,togetherDown,TreeEq}`, `Receipt.Shared.{turns,degrees,ownerPath,queryOfTree,ownerCells,alignedCells,referenceCells}`, `ReachedObservation.cells`, `orderedObservation`, and `reachedStart_iff`.
   - `6` across/replay modules (`672` LoC `measured`: `ReaderInstalledSelectedResult2752.lean`, `Uniform2752Nonce{BuilderShared,PublicTogether,ReplayWon,HitUnique,PhysicalPair}.lean`) proving `Payment.selectedAcross`, `SameDomain.{shared,model}`, `ModelBuild.replayWon`, `ReplayWon.selected`, `searchSide`, and two-hit `Search.commonWon`.
2. **Gap 1 (`Uniform2752NonceMemberCarry.lean`, `55–85` LoC `estimated`, `15–30 s` VM build `estimated` — §6.2 of `Carbon3ReachedPaidCells.md`)**:
   - Define `EligibleAt (r : RawTable) (h : Hash) (p : P) (l : Receipt)` using `TopReplay.trueLeaf`'s RHS `evalWithAnswerFn (TopReplay.mixed r h) (layerLeaves 0 3 0)` (`Uniform2752NonceTopStep.lean:248`), `CoeffAt`, `Scheduled`, and `l.DirectReads h` — zero dependence on `menu` or `orderedData`.
   - Prove `EligibleAt` uniqueness via `TopReplay.passRead` + `SignerHeap.topFields` + 3-layer `Search.commonWon`, and `< 2^64` range via `readTarget s = (s.getMem 0x18f0).toNat < 2^64` (`BitVec.isLt`).
   - Define `memberCarry (t : Member F T a D R) (p : P) : Fin (2^64)` via `dite` on `∃ l, EligibleAt t.val.2.1.1 (ordinaryHash t) p l`. Since `orderedData` leaves `raw` and `ordinaryHash` unchanged (`rfl`), this proves `ReachedCarry input d f memberCarry hb Q t` $\implies$ `ReachedStart` $\implies$ `orderedObservation` $\implies$ `ReachedPaidCells` unconditionally (eliminating `ReachedStart` from `PaidOrderedInputs` at `Uniform2752NonceOwnerMarked.lean:65`).
   - **CRITICAL §8 UPGRADE (`offerCarry` over `EligiblePaid` instead of `Receipt`-only `memberCarry` for `PaidInactiveSuccess` in `paidOrderedDraw`)**: `opus-g1` caught a real gap in quantifying `memberCarry` over `Receipt`: `PaidInactiveSuccess` (`OwnerRanks.lean:41`) requires `Ordered.observed ... (f.start t p) (f.higher t p) = some r` at inactive places where `Offered w.sk w.h p` holds. Arbitrary carry `0` fails `LocalSeek` `0x18f0` target matching, and `Offered` (`NonceOffered.lean:39`) only gives `ReturnedOffer` (before the final ring stage), so a ring-less `Offered` place has **no `Receipt`** and would make `Receipt`-only `memberCarry` default to `0`! **Fix (§8.2–§8.3)**: Every `ReturnedOffer` (`R9aPaymentSplit2752.lean:27`) already contains `(Launch, RingCut)`! Quantifying **`offerCarry t p`** over **`x : Paid` satisfying `EligiblePaid t.val.2.1.1 (ordinaryHash t) p x`** (`x.p = p ∧ (∃ d₀ w₀ u₀, Launch x d₀ w₀ ∧ RingCut x d₀ w₀ u₀) ∧ Top.leaves eq ∧ CoeffAt ∧ Scheduled ∧ DirectReads`) is **still 100% menu-independent (zero circularity before `orderedData`, zero active/inactive patching)** AND never defaults to `0` on **any** usable `Offered w.sk w.h p` (Theorem 8.4), supplying the exact `LocalSeek x.p (Payment.result x .ht0).2.2 (f.start t p)` for **both** active `ReachedCarry` (`ReachedPaidCells`) **and** inactive `PaidInactiveSuccess` (via `mixedReached` + Census `5.4.3.3.7` `GoodAt.observed`)! Verified in Suite `F6` (`6/6` suites passing in `tools/falsify_reached_paid_cells.py`).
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
