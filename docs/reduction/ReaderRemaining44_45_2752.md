# Reader `RemainingReaderHypotheses` (3): Census Rows `4.4` and `4.5`

- **Branch**: `bramcohen/carbon-2-reader-44-45`
- **Target Consumer**: `Uniform2752ReaderInputs2752.RemainingReaderHypotheses` on `origin/bramcohen/neon-2-reader-456` @ `6d3d379e0ca6b583d9adebc79eb1ba669de17798` (extending `978a0a849b` with `K0–K4` wired; `neon-2` wires Lean)
- **Census Scope**: Stage-4 closure of **`4.4`** (`fee`, `η`, `idle`, `hfee`, `hη`, `D0..Jx`, `hD0..j0`, `eD`, `eM`, `eA`, `budget`, `hI_pop`, `hKb`, `hL_pop`) and **`4.5`** (`GD`, `Tf`, `hΔ`, `hgate`, `Keep`, `I`, `L`, `y`, `Active`, `hAct`, `issued : IssuedEvidence`, `Fits`, `xsA`, `yA`, `x1`, `hX`, `fits`, `hIL`, `so`, `signal`)

---

## 1. Stage 1 — Audit of Existing Lean, Three Catches Before Wiring, Approach, and Estimates

### 1.1 Three Concrete Interface Catches Surfaced in Stage 1

1. **Catch C1 — `Signing.digest` `held d.active` vs `held r.accepted` Mismatch Between `4.4` (`erun`) and `4.5` (`S.B.layer`)**:
   - In `src/ReaderInstalledPanel2752.lean:28-46` (`6d3d379e0c`), `Signing` has field `accepted : P → Prop := fun _ => True` and helper `digestAccepted`, **but `r.digest d h` still filters by `if held d.active p`**, and `r.issue d h m` opens `(opening (config r.game) (starts r.salt) (r.digest d h) m)`.
   - Meanwhile, in `4.1` / `N7` / `K2` (`ReaderConcretePopulation2752.freshRowCount`), `u.2.1 : DigTab` is sampled from `ReaderCharge.optionsAt`, which retains places by the normalized tag mask **`productFail (L2752 D) (W2752 ...)` = `Census.keep` (`r.accepted`, without `Nodup`)**, whereas physical cache activity `d.active` (`(d.cache t).active`) requires **`Census.keep` AND `Nodup` of the examined variable lists** (`ReaderMaskPlan2752.md` preamble & §2).
   - **Why `held d.active` in `r.digest` breaks both `4.4` and `4.5`**:
     - In **`4.4` (`hfee`, `hη`)**: if a salt-message pair `(z, m)` picks a place `p` with `r.accepted p` (`Census.keep = true`) but `¬ d.active p` (`Nodup` false), `u.2.1` (`optionsAt`) has `some y.toFin`, so `erun` opens at `z` and gets payload `none` from the active-guarded catalog; whereas `r.digest d h` (with `held d.active`) has `none`, so `S.B.layer` **skips `z` and can open at a later salt `z' > z` in `d.active` returning `some sig'`**, desynchronizing `erun` from `S.B.layer`!
     - In **`4.5` (`MaskExcludes`)**: a paid retry failure in `paidSplit` (`FailedAt x row t`) proves stage-`f` failure (`¬ r.accepted`), **not** a `Nodup` failure; with `r.digest` testing `held r.accepted p` (and `d.active ⊆ r.accepted`), `MaskExcludes` needs only `decide (held r.accepted v) = false` on stage-`f` failures, while at the winning output `w.kept (w.place m z)` (`d.active`) implies `held r.accepted x.p` (`hlive`).
   - **Exact Fix**: Per `ReaderMaskPlan2752.md` §2, change `Signing.digest` (`ReaderInstalledPanel2752.lean:28`) to filter by **`if held r.accepted p then some y.toFin else none`** (keeping `routedRows` / `w.kept` guarded by `d.active`, and setting `r.accepted := ¬ productFail ...` in `directSource` with `h_act_sub : ∀ t p, (d.cache t).active p → r.accepted p`). Update `Match.cells` and `OpeningWinner.MaskExcludes` to use `r.accepted` instead of `w.kept` in the `DigTab` mask while keeping `w.kept` on the winning `routedRows` lookup (`~25` lines changed across `ReaderInstalledPanel2752` + `OpeningWinner`).

2. **Catch C2 — `RemainingReaderHypotheses` Quantifies Over Arbitrary `(proj, S)` Without Tying `proj` or `S.d` (`DirectData`) to Concrete Soundness Invariants**:
   - In `Uniform2752ReaderInputs2752.lean:191-203`, `RemainingReaderHypotheses a Q sel proj S` takes *arbitrary* `proj : TagLeafProjection tg.T.B` (e.g. `defaultTagLeafProjection` at line 169 with `carry = 0, coins = 0, pk = 0`, zero-fee dummy `desk`) and *arbitrary* `S : ConcretePopulationSpec ...` whose `S.d : DirectData` (`ReaderConcretePopulation2752.lean:94`) currently carries **zero** soundness fields on `d.catalog`, `d.cache`, `d.row`, or `d.release`.
   - `hfee`/`hη` are false for `defaultTagLeafProjection` (whose `suffixFee = 0` cannot upper-bound positive `budget`), and `IssuedEvidence` / `hI_pop` / `hKb` are false for unconstrained `S.d` (e.g. `d.catalog t = fun _ => none`).
   - **Exact Fix**: Define a companion structure `ConcreteDirectSpec a Q sel proj S` (or extend `ConcretePopulationSpec` + replace `defaultTagLeafProjection` by the concrete `tagLeafProj2752`) packaging the concrete invariants of `(proj, S.d)`:
     1. `d.catalog t = CatalogMatch.routedRows (sourceOf S.d t) (domain a Q)` (`hrows`);
     2. `r.accepted` = tag `Census.keep` mask with `(d.cache t).active ⊆ r.accepted`, matching `obsHead_fresh` (`C1`);
     3. `DirectAgreement`, `UpperBasis` + `UpperRows`, and `RankEvidence` on `S.d` + `S.readout` (the exact `countedPopulation` premises in `Uniform2752NonceCounted.lean:72`);
     4. `proj` (`TagLeafProjection`) carries the tag's `(carry, coins, pk)` and the R6 8-kind `seedBid` classifier desk (`ReaderSuffixCharges2752.md` §2) aligned with `S.B` on `gridTag = some b`.

3. **Catch C3 — `S.rows = directRows` Uses `countedPopulation` + Per-`ω` `drawCharge_at` on the Shared `S.back` (Not `scannedPopulation`)**:
   - In `ConcretePopulationSpec` (`ReaderConcretePopulation2752.lean:243, 323`), `S.rows := directRows S.d (bank a Q)` and `S.back` + `S.readout` are **already chosen once** via `back_phys_and_readout` (`opus-b1` `D5`) to satisfy **both** `Physical S.B` and `PoolReadout` on `S.B = installedDraw S.rows Q (sites a Q) S.back`.
   - Therefore `IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)` holds on **that exact `S.back`** (member-wise via `indexAt S.rows Q (sites a Q) S.back ω`), and `hI_pop` + `hKb` on `S.B` route through **`SignedRow.countedPopulation`** + **`SignedRow.directCache`** (`Uniform2752NonceCounted.lean:72`, `Uniform2752NonceDirectCache.lean:119`) instantiated with `S.readout`'s `PoolReadout` splitting (`PoolReadout.split/identity/shuffle/seed/cover/raw`, `S.readout.index`), avoiding `scannedPopulation`'s separate existential `b`!
   - Furthermore, `RemainingReaderHypotheses.hKb` (`line 320`) is **per-exterior (`∀ ω`)**, whereas `countedPopulation.2` (`drawCharge`, `Uniform2752NonceDrawCharge.lean:51`) sums over `∑ o`. Because `places_card` (`Uniform2752ReaderPopulationGrid.lean:38`) and `Uniform2752NonceTransfer.{onBound, offBound}` (`lines 94-110`) hold **pointwise at every `(o, a', s')`** (`119808 * places ≤ drawStars + 119808 * drawMids` when `S.B.usable o`, and `119808 * places ≤ 119808 * (26 * 2^40) = 3115008 * 2^40` when `¬ S.B.usable o`), summing over `(a', s') : Half × Half` at fixed `ω` gives a 15-line per-`ω` theorem `drawCharge_at` matching `hKb` with zero edits to `ReaderGridPPop2752`!

---

### 1.2 Complete Inventory: What Already Has Lean vs What Must Be Written

#### A. Row `4.5` (`IssuedEvidence`, `issuedAt_of_routed` premises, `GD`/`Tf`, `fits`, `hIL`, `so`, `signal`)

| Obligation | Status on `neon-2-reader-456` (`6d3d379e0c`) | Existing Lean File & Size (Measured) | Remaining Math / Glue Needed |
|---|---|---|---:|
| `r.selector = none` (all members) | **DONE in Lean** | `Uniform2752NonceDirectCache.lean:69` (`6,435` B) | `rfl` on `S.rows = directRows S.d (bank a Q)` |
| `top : ∀ ω i j, scanAt ...` | **DONE in Lean** | `Uniform2752NonceDirectCache.lean:94` (`directScan`) | Already wired at `Uniform2752ReaderInputs2752.lean:395` |
| `hdirect : DirectGate.Fixed s.menu` | **DONE in Lean** | `Uniform2752NonceDirectCache.lean:77` (`directFixed`) | Direct call `directFixed S.d (bank a Q) Q mem` |
| `Match.issue_advance` + `grid_agreeStep_of_issued` | **DONE in Lean** | `ReaderInstalledIssued2752.lean` (`2,942` B) + `Uniform2752ReaderAgreeStep2752.lean` (`10,385` B) | Adapt `Match.cells` / `OpeningWinner` to `r.accepted` (**Catch C1**, `~25` LOC) |
| `htraced` (`∃ l, l.At ... ∧ l.Traced`) | **90% in Lean** | `Uniform2752NonceTracedReceipt.lean:56` (`tracedOf`, `7,089` B) + `R9aPaymentSplit2752.lean:85` (`paidSplit`) | Supply `hplace : x.p = w.place m z` (`12` LOC from `answer_eq_ask` + `Draw2754P.read_pick`) + `hexcl` |
| `fit : s.Fits D w` & `hpair : r.pair = s.pair` | **90% in Lean** | `Uniform2752NonceReturnRelation.lean:70` (`Source.fitted`) | Instantiate `s := sourceOf S.d mem` (`hpair` is `rfl`) via `runMatch` + `trialPoint` + `installedCoeff` + `directOptional`/`activeTop` (`35` LOC) |
| `hexcl` (`MaskExcludes` for all `m`) & `hlive` | **Open (`4.5.7`)** | `Uniform2752NonceOpeningWinner.lean` (`10,777` B) + `SignLogA5Visit2752.lean` | Prove `paidSplit` failure branch (`FailedAt x row t`) places `x.p`'s stage-`f` address in `F = productFail` (`¬ r.accepted`), so `addrEq f v x.p → held r.accepted v = false`; on winning branch `w.kept (w.place m z)` + `d.active ⊆ r.accepted` gives `hlive` (`110–160` LOC) |
| `hrows` & `hprod` (`ProducedAgreement s D`) | **Partial Lean (`5.7.2–4`)** | `Uniform2752NonceCatalogMatch.lean` (`7,127` B) + `Uniform2752NonceDirectGate.lean` (`4,894` B) + `Uniform2752NonceReturnFields.lean` + `ReaderFieldsAgreement2752.lean` | `hrows` is `rfl` from `d.catalog t := routedRows (sourceOf t) D`. Prove `ProducedAgreement` (`l.Traced → r.Traced → l.Shared r → l.Fields r`) composing `DirectGate.offer`/`read` (`bank` + upper `MarkRead`), `PaintedAt` (`saved` slots `1, 4..47`), `TreeEq`/`Unchanged` (`left, right, ring`), and `Receipt.Traced` (`nonce, leaf, siblings`) (`220–320` LOC) |
| `GD`, `Tf`, `hΔ`, `hgate` | **90% in Lean** | `ReaderGateDisj2752.lean:245` (`GridData.gate`) + `SignLogInstalledGridTemplate2752.lean:60` (`Template.draw`) | Extract key-independent `GridData` fields from `S.P.gate ⟨ω.1.1, ω.2⟩ 0 0` and set `Tf ω a' s' := (S.B.gate ω a' s').T` (`40–60` LOC) |
| `Keep..Fits`, `x1`, `hX`, `hAct`, `fits`, `hIL` | **90% in Lean** | `ReaderWriterLaunch2752.lean:80-128` (`Trial.{x1, hX, fits, hIL}`, `5,448` B) | Transport `Trial` fields of `w = runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')` across `SignedRow.grid` (`OnDraw`) + `scopeWalk` (`45–65` LOC) |
| `y, xsA, yA, so, signal` | **80% in Lean** | `ReaderVerifierRelease2752.lean:136` (`release_pair`, `8,451` B) + `ReaderSignal2752.lean` (`4,415` B) | Supply `Machine` + `Installed` on the terminal `N = Q - 6` history `es = (Run ... (Q - 6)).1.2` via `OnDraw` and `VerifierRelease.release_pair` (`90–130` LOC) |

#### B. Row `4.4` (`idle`, `hfee`, `hη`, `hD0..j0`, `eD`, `eM`, `eA`, `budget`, `hI_pop`, `hKb`, `hL_pop`)

| Obligation | Status on `neon-2-reader-456` (`6d3d379e0c`) | Existing Lean File & Size (Measured) | Remaining Math / Glue Needed |
|---|---|---|---:|
| `idle` (`gridTag = none → fee + ind η = 0`) | **Trivial given `K2`** | `ReaderConcretePopulation2752.lean:383` (`idle_of_unusable`, `23,565` B) | Gate `fee` and `η` by `if gridTag ... = some b ∧ S.B.usable ω` (`10` LOC) |
| `D0..Jx`, `hD0..j0`, `budget` | **Core in Lean** | `ReaderLiveFees2752.lean` (`LiveKind`, `charge_le_row`, `budget_of_kinds`, `11,802` B) + `ReaderResidual2752.lean:59` (`ind_hitMid_le_middleCount`) | Concrete 8-kind R6 classifier (`ReaderSuffixCharges2752.md` §2) on `(S.B.layer ω, S.B.suffix ω)` giving `hD0`, `hM`, `hA`, `hJ`, `d0..j0`, and `budget_of_kinds` (`120–170` LOC) |
| `hfee` & `hη` (coupling to `erun` `suffixFee`/`suffixHit`) | **Partial Lean** | `ReaderSourceObservation2752.lean:77` (`joinTape_tail`) + `Uniform2752ReaderBill.lean` + `Uniform2752ReaderSuffix.lean` | Prove suffix step coupling between `erun (config g) u.1 u.2.1 (s.player u.2.2)` (after `4` startup asks via `joinTape_tail` and **Catch C1** `r.accepted` alignment) and `Run ((schema (S.B.layer ω)).service (S.B.suffix ω))` (`140–200` LOC) |
| `eD`, `eM`, `eA` (summed family hit bounds) | **Generic engine in Lean** | `ReaderLiveFees2752.lean:52, 85` (`fibre_hits`, `union_hits`) + `Uniform2752ReaderExteriorFees.lean:54` (`exterior_fees`) | Reindex `S.B` live subtype via `Template` link (cancelling `Tables D × P.spare`) and instantiate `fibre_hits` on the 3 pre-answer families: deep/quarter (`H0`), middle (`readerGamma * Z`), and upper polynomial evaluation (`Hu`, `2g + 1` digits across `43, 83, 43, 35`) (`180–260` LOC) |
| `hI_pop` & per-`ω` `hKb` | **90% in Lean** | `Uniform2752NonceCounted.lean:72` (`countedPopulation`, `6,664` B) + `Uniform2752NonceDirectCache.lean:119` (`directCache`) + `Uniform2752NonceTransfer.lean:94-110` (`onBound`, `offBound`) | Instantiate `countedPopulation` on `(S.rows, S.back, S.readout)` (**Catch C3**) for `hI_pop`, and prove 15-line per-`ω` `drawCharge_at` from `CopyData` + `onBound`/`offBound` for `hKb` (`55–80` LOC) |
| `hL_pop` (verifier link collision bound) | **85% in Lean** | `ReaderPopSuppliers2752.lean:75` (`hL_pop_of_preExchange`, `8,535` B) + `ReaderResidual2752.lean:492` (`hL_of_tapes`, `44,495` B) | Factor `S.P.space (Q - 6) = LocalPool E D (Q - 6) ≃ (E × Tables D) × Tp (Q - 6)` and supply `Nonterm`/`PairEv` 256-bit target counts (`h₂ = 4m`, `h₃ = 5f + 6f²`) (`60–90` LOC) |

---

### 1.3 Proposed Module Split & Resource Estimates (for `neon-2` Wiring)

All `5` proposed modules are pure symbolic / finite-sum proofs (**zero `decide` tables, zero `native_decide`**):

| Proposed Module (`src/`) | Census Rows | Responsibility | Est. LOC | Est. Raw Bytes | Est. 1-CPU Replay |
|---|---|---|---:|---:|---:|
| `ReaderMaskAccepted2752.lean` *(+ 25-line C1 patch in `ReaderInstalledPanel2752` / `OpeningWinner`)* | `4.5.7`, `1.1.1.13.4.8.3.1` | Fix `Signing.digest` to `held r.accepted` (**Catch C1**); prove `paidSplit` stage-`f` failure → `MaskExcludes` (`hexcl`), `hplace`, and `d.active ⊆ r.accepted` → `hlive` | `140–200` | `4,800–7,000` B | `6–14` s |
| `Uniform2752NonceProducedAgreement2752.lean` | `4.5.4`, `5.7.2–4` | Prove `ProducedAgreement` (`hprod`) on `Receipt.Traced` (`DirectGate` + `MarkRead` + `PaintedAt` + `TreeEq`/`Unchanged` → `Receipt.Fields`) and discharge `IssuedEvidence` on `(S.rows, S.back)` | `230–330` | `8,000–11,800` B | `10–22` s |
| `ReaderInstalledWalkGates2752.lean` | `4.5.6`, `1.1.1.13.4` | Construct `GD : GridData`, `Tf`, `hΔ`, `hgate`; lift `Trial.{x1, hX, fits, hIL}` and `VerifierRelease.release_pair` (`so`, `signal`) across `OnDraw` + `scopeWalk`; discharge `hI_pop`, per-`ω` `hKb` (`drawCharge_at`), and `hL_pop` (`hL_pop_of_preExchange`) | `220–310` | `7,600–11,000` B | `8–18` s |
| `ReaderInstalledLiveFees2752.lean` | `4.4.1–6` | Concrete 8-kind R6 classifier (`D0..Jx`, `hD0..j0`, `budget_of_kinds`) and `fibre_hits` / `union_hits` family bounds (`eD`, `eM`, `eA`) on `S.B` | `230–340` | `8,000–12,000` B | `9–19` s |
| `ReaderInstalledSuffixBill2752.lean` | `4.4.7`, `1.1.1.13.3` | Couple `erun` suffix steps (`joinTape_tail` + `r.accepted` `DigTab`) to `S.B.layer` (`idle`, `hfee`, `hη`) and assemble `RemainingReaderHypotheses` from `ConcreteDirectSpec` (**Catch C2**) | `160–240` | `5,600–7,700` B | `5–12` s |
| **Total (`4.4` + `4.5` closure)** | `4.4`, `4.5` | — | **`980–1,420`** *(estimated)* | **`34,000–49,500` B** *(estimated)* | **`38–85` s** *(estimated)* |

---

### 1.4 Stage 2 Plan (Executing Next)

1. **Stage 2a — Deterministic Falsification & Verification Script (`docs/reduction/scripts/ReaderRemaining44_45Check2752.py`)**:
   - Reproduce and test **Catch C1** (`held d.active` vs `held r.accepted` desynchronization between `erun` and `S.B.layer` on a synthetic `Census.keep ∧ ¬ Nodup` witness, and verify exact coupling after switching `Signing.digest` to `held r.accepted`).
   - Verify **Catch C3** (pointwise per-`ω` `hKb` bound `119808 * places ≤ drawStars + 119808 * drawMids` on usable `ω` and `119808 * (26 * 2^40) = 3,115,008 * 2^40` off usability, plus exact `gamma_absorb` margin `(1 + 119808 * floorQ) * readerGamma ≤ readerGamma'`).
   - Verify **`4.4`** 8-kind R6 `actionTable2752` row-by-row `budget` inequality, `joinTape_tail` 4-ask offset, upper polynomial evaluation ceilings `(43, 83, 43, 35)` (`2g + 1` digits at modulus `q_field`), and `hL_pop` target cardinalities `N f^2 + C(N, 2) f^2 (h_2 + 3 h_3) ≤ 6 N f^2` across `Q ≥ 380,724`, `Q - 2 ≤ 2^127`.
   - Verify **`4.5`** `paidSplit` 4-stage `addrEq` exclusion (`ht2`, `ht1`, `ht0`, `owner`) → `Past.winner` → `opening = some (issuedKey w m z)` and 144-word `Reads.Agree` (`savedSlot` `1, 4..47, 69..90, 91..111, 112..133` + `left, right, bank, nonce, ring, root, leaf` + 36 `siblings`) → `routedRows_pack`.
2. **Stage 2b — Full Worked Paper Proof (`§§2–4` of this note)**:
   - Exact Lean structure definitions (`ConcreteDirectSpec`) and theorem signatures matching `neon-2-reader-456` @ `6d3d379e0c`, plus transcription-grade proofs of every obligation in `4.4` and `4.5`.

---

## 2. Exact Drop-In Lean Patch for Catch C1 (for `neon-1`)

Every caller of `Signing.digest`, `Signing.accepted`, `Match.cells`, `Match.install`, `MaskExcludes`, `opening_eq_issuedKey`, `tracedOf`, `issuedAt_of_routed`, and `DirectData` across `origin/bramcohen/neon-2-reader-456` (`6d3d379e0c`) lives in **six files**. Applying the following drop-in edits fixes Catch C1 (`Signing.digest` filtering on `held r.accepted` rather than `held d.active`, aligning `4.4` `erun` `optionsAt` with `4.5` `S.B.layer` while keeping `routedRows` / `w.kept` guarded by `d.active`) with zero downstream breakage:

### 2.1 `src/ReaderInstalledPanel2752.lean` (lines 62–147)

- Replace `digest` and `digestAccepted` (lines 62–76):
```lean
def digest : DigTab := fun key =>
  let y := h (msg key.1 key.2)
  (pick (mark r.pair) y).bind fun p => if held r.accepted p then some y.toFin else none

theorem digest_eq_of_accepted_eq_active (same : r.accepted = d.active) :
    r.digest d h = fun key =>
      let y := h (msg key.1 key.2)
      (pick (mark r.pair) y).bind fun p => if held d.active p then some y.toFin else none := by
  rw [same]; rfl
```
- Replace `Match.cells` and `Match.install` (lines 126–146):
```lean
theorem Match.cells (off : r.selector = none) (m : Message) (u : ℕ) (bound : u < 2^25) :
    (x.panel off).H ((x.panel off).d.line ((x.panel off).r m) u,m) =
      (pick (mark r.pair) (answer (tailEntry w.sk m) w.h u)).bind fun p =>
        if held r.accepted p then some (answer (tailEntry w.sk m) w.h u).toFin else none := by
  let v := (x.panel off).d.line ((x.panel off).r m) u
  have eq : h (msg v m) = answer (tailEntry w.sk m) w.h u := by
    have same := message_eq x.row (drawKeeps x.grid) _ (x.msgMem v m) (msg_low m v)
    exact same.symm.trans (congrArg (fun q : Query => w.h q) ((x.panel off).frame m u bound))
  change (pick (mark r.pair) (h (msg v m))).bind (fun p =>
    if held r.accepted p then some (h (msg v m)).toFin else none) = _
  rw [eq]

theorem Match.install (off : r.selector = none) (hacc : r.accepted = d.active)
    (m : Message) {tree}
    (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair)
    (boot : Returned w.sk m w.h r.pair tree)
    (live : ∀ p, w.kept p → ∃ t, Witness w.sk m (mark r.pair) w.h p t) :
    w.InstalledAt (x.panel off) m r.pair tree := by
  refine ⟨height,token,top,boot,live,fun u hu => ?_⟩
  simpa only [hacc, ← x.active] using x.cells off m u hu
```
*(In `src/ReaderInstalledEvidence2752.lean:101–131`, the 3 unused legacy theorems `Match.activeRows`, `Match.prior`, `Match.split` have `0` external callers across `src/`; either add `(hacc : r.accepted = d.active)` to those 3 signatures and pass `hacc` into `x.install off hacc`, or delete lines 101–134.)*

### 2.2 `src/Uniform2752NonceOpeningWinner.lean` (lines 55–196)

 Parameterize `MaskExcludes`, `reachedPlan`, and `scanWinner` by `(accepted : P → Prop)` instead of `w.kept`, and add `(hsub : ∀ q, w.kept q → r.accepted q)` to `opening_eq_issuedKey`:
```lean
/-- Mask-plan exclusion along a reached signing execution: any paid visit failing at stage `f`
excludes all addresses sharing `(f, p)` from `held accepted`. -/
def MaskExcludes (w : Trial Empty) (accepted : P → Prop) (pair : Node × Node) (m : Message) : Prop :=
  ∀ (u : ℕ) (p : Place) (f : Stage),
    pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
    evalWithAnswerFn w.h
      (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
        (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
    ∀ v, addrEq f v p → decide (held accepted v) = false

def reachedPlan (w : Trial Empty) (accepted : P → Prop) (pair : Node × Node) (m : Message)
    (excl : MaskExcludes w accepted pair m) : Plan where
  mark := mark pair
  word u := answer (tailEntry w.sk m) w.h u
  retained p := decide (held accepted p)
  failed u f :=
    ∃ p, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p ∧
      evalWithAnswerFn w.h
        (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
          (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f
  excludes u p f hp hfail v had := by
    obtain ⟨p', hp', hbad⟩ := hfail
    have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst heq
    exact excl u p f hp hbad v had
```
- In `scanWinner`, replace `(excl : MaskExcludes w pair m)` by `(accepted : P → Prop) (excl : MaskExcludes w accepted pair m)` and `reachedPlan w pair m excl` by `reachedPlan w accepted pair m excl`.
- In `opening_eq_issuedKey`, add `(hsub : ∀ q, w.kept q → r.accepted q)` and replace `(excl : MaskExcludes w r.pair m)` by `(excl : MaskExcludes w r.accepted r.pair m)`; in its `hlive` subproof (line 180), lift `hkept : held w.kept xp.p` to `held r.accepted xp.p` via `hsub _ hkept` (`exact decide_eq_true (hsub _ hkept)`).

### 2.3 `src/Uniform2752NonceTracedReceipt.lean` (line 56) & `src/Uniform2752NonceCatalogMatch.lean` (line 102)

- In `TracedReceipt.tracedOf` (`line 56`), add `{accepted : P → Prop}` and change `excl` to `(excl : OpeningWinner.MaskExcludes w accepted s.pair m)`, passing `accepted excl` to `OpeningWinner.scanWinner`.
- In `CatalogMatch.issuedAt_of_routed` (`line 102`), add `(hsub : ∀ q, w.kept q → r.accepted q)` and change `hexcl` to `(hexcl : ∀ m, OpeningWinner.MaskExcludes w r.accepted r.pair m)` (passing `r.accepted (hexcl m)` to `OpeningWinner.scanWinner` inside `hlive`'s `Classical.choose` type, and `hsub` into `OpeningWinner.opening_eq_issuedKey x off hsub top out (hexcl m) (hlive m z out kept)`).

### 2.4 `src/Uniform2752NonceDirectCache.lean` (lines 52–74)

Add `accepted : M → P → Prop` to `DirectData` and install it in `directSource`:
```lean
structure DirectData (M : Type) where
  row : M → SignedRow Supplier.Var
  cache : M → Supplier.Cache
  quarterExam : M → Ring → Prop
  profile : P → Fin 3
  cap : ℕ → ℕ
  release : M → History size → Query → Bool
  catalog : M → TicketRow.Table
  accepted : M → P → Prop

def directSource (t : Member F T a D R) : MenuSource :=
  let r := scanInput (pinnedRow d) t
  { cache := d.cache t
    profile := d.profile
    cap := d.cap
    hide := grantHide d.profile d.cap (ordinaryHash t)
    row := {r with signing :=
      {r.signing with selector := none, rows := d.catalog t, accepted := d.accepted t}}
    raw := t.val.2.1.1
    release := d.release t }
```

---

## 3. Exact Lean Structure & Theorem Signatures for `4.4` and `4.5` (for `neon-2`)

In `namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log` (with the opens of `src/Uniform2752ReaderInputs2752.lean` and `ConcretePopulationSpec.{D, hb, C, F, tg}` in scope):

### 3.1 Canonical `ReturnChoice.Source` per Installed Member & `ConcreteDirectSpec` (Catch C2)

For each member `mem : Member (F a Q) (tg a Q sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N)`:
```lean
def sourceOfDirect (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _))
    (mem : Member (F a Q) (tg a Q sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)) :
    ReturnChoice.Source Supplier.Var :=
  letI := S.memberTab
  { menu := (compiled S.rows Q mem).menu
    seed := (S.rows mem).seed
    hash := _root_.Alias29.Contest.extend (domain a Q) ∅ (MemberTab.tab mem)
    raw := mem.val.2.1.1
    salt := (S.rows mem).signing.salt
    pair := (S.rows mem).signing.pair }
```

`ConcreteDirectSpec` packages the concrete invariants of `(proj, S.d)` needed to discharge `RemainingReaderHypotheses a Q sel proj S`:
```lean
structure ConcreteDirectSpec
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2 ^ 127)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidFocusedCalls (D := domain a Q) (bank a Q))).2.2.LiveLeaf
      (fun k => usable (F a Q k)) → Draw)
    (proj : TagLeafProjection (tg a Q sel).T.B)
    (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)) : Type 1 where
  /-- `4.5`: `d.catalog` is the deterministic traced `routedRows` catalog on `domain a Q`. -/
  h_catalog : ∀ mem, S.d.catalog mem =
    CatalogMatch.routedRows (sourceOfDirect S mem) (domain a Q)
  /-- `4.5.7` (Catch C1): physical cache activity implies tag-level `accepted` (`Census.keep`). -/
  h_act_sub : ∀ mem p,
    letI := S.memberTab
    (compiled S.rows Q mem).menu.active p → S.d.accepted mem p
  /-- `4.5.7`: reached `paidSplit` failure at stage `f` excludes stage-`f` addresses from `accepted`. -/
  h_excl : ∀ (z : carrier S.rows Q (sites a Q) × Half × Half)
    (u : S.B.usable z.1) (m : ShrincsGolf.Message),
    letI := S.memberTab
    let mem := indexAt S.rows Q (sites a Q) S.back ⟨z.1, u⟩
    OpeningWinner.MaskExcludes (runTrial S.rows Q (sites a Q) S.back (trials a Q) z)
      (S.d.accepted mem) (S.rows mem).signing.pair m
  /-- `4.5.4` / `5.7.2–4`: two traced receipts at the same literal ticket agree on `Receipt.Fields`. -/
  h_prod : ∀ mem,
    ReturnChoice.Source.ProducedAgreement (sourceOfDirect S mem) (domain a Q)
  /-- `4.4` (Catch C3): `DirectAgreement`, `UpperRows`, and `RankEvidence` feeding `countedPopulation`
      and pointwise `drawCharge_at` on the shared `(S.rows, S.back, S.readout)`. -/
  h_direct_agree :
    letI := S.memberTab
    SignedRow.DirectAgreement S.d (bank a Q) Q (sites a Q) S.back (trials a Q) S.readout
  upper_basis :
    letI := S.memberTab
    Physical.UpperBasis (PoolReadout.Basis a (Replicas S.rows Q (sites a Q)))
  h_upper_rows :
    letI := S.memberTab
    SignedRow.UpperRows S.rows Q (sites a Q) S.back (fun z => (S.readout.index z).1) upper_basis
  h_rank_ev :
    letI := S.memberTab
    SignedRow.RankEvidence S.rows Q (sites a Q) S.back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
      PoolReadout.secret
      (SignedRow.directCache S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
        S.readout h_direct_agree)
  /-- `4.4.1–7`: R6 8-kind classifier & `PhysicalTag.at_suffix` alignment on `gridTag = some b`. -/
  kindAt : {ω : S.P.space (Q - 6) // S.B.usable ω} → ℕ → Option LiveKind
  rowAt : {ω : S.P.space (Q - 6) // S.B.usable ω} → ℕ → Fin 14
  h_kind_row : ∀ ω i, i < Q - 6 → ∀ k, kindAt ω i = some k → rowAt ω i = k.row
  h_seed_le : ∀ ω,
    (J (states (S.B.labels ω) (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (Q - 6)) : ℚ) ≤
      liveJ (kindAt ω) (Q - 6)
  h_star_le : ∀ ω a' s',
    letI := S.memberTab
    drawStars S.B ω.1 a' s' ≤ liveStar (kindAt ω) (Q - 6)
  h_mid_le : ∀ ω a' s',
    letI := S.memberTab
    drawMids S.B ω.1 a' s' ≤ liveZ (kindAt ω) (Q - 6)
  /-- `4.4.3–5`: pre-answer family fibre bounds (`eD`, `eM`, `eA`) on `S.B`. -/
  h_eD_fib :
    (∑ ω : {ω // S.B.usable ω}, ∑ a' : Half, ∑ s' : Half,
      ind (∃ i < Q - 6, HitDQ (S.B.layer ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω)
        ((S.B.gate ω 0 0).Q) ((S.B.gate ω 0 0).zavail) i)) ≤
    ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveH0 (kindAt ω) (Q - 6)
  h_eM_fib :
    (∑ ω : {ω // S.B.usable ω}, ∑ a' : Half, ∑ s' : Half, drawMids S.B ω.1 a' s') ≤
    readerGamma * ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveZ (kindAt ω) (Q - 6)
  h_eA_fib :
    (∑ ω : {ω // S.B.usable ω}, ∑ a' : Half, ∑ s' : Half,
      ind (∃ i < Q - 6, HitUp (S.B.layer ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω)
        ((S.B.gate ω 0 0).U) i)) ≤
    ∑ ω : {ω // S.B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveHu (kindAt ω) (Q - 6)
  /-- `4.4.7` & `4.5`: suffix fee/hit coupling (`PhysicalTag.at_suffix` under Catch C1) and
      `VerifierRelease.release_pair` + `hL_pop_of_preExchange` link witness. -/
  η_ev : S.P.space (Q - 6) → Half → Half → Prop
  L_ev : S.P.space (Q - 6) → Half → Half → Prop
  xsA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Half → Half →
    List _root_.Alias29.U2754.Digest.Answer
  yA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Half → Half →
    _root_.Alias29.U2754.Digest.Answer
  h_η_off : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none → ¬ η_ev i.1 i.2.1 i.2.2
  h_suffix_fee : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) (hu : S.B.usable i.1),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let s := (proj.panels (domain a Q) (tg a Q sel).T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt (F a Q) (tg a Q sel).T Q
      (slots (tg a Q sel).T a Q (proj.panels (domain a Q) (tg a Q sel).T) b₀) (tg a Q sel).hu b
    let u := gridObs _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = some b →
      rowFee (rowAt ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u
  h_suffix_hit : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let s := (proj.panels (domain a Q) (tg a Q sel).T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt (F a Q) (tg a Q sel).T Q
      (slots (tg a Q sel).T a Q (proj.panels (domain a Q) (tg a Q sel).T) b₀) (tg a Q sel).hu b
    let u := gridObs _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = some b →
      η_ev i.1 i.2.1 i.2.2 → s.marked g u
  h_release : ∀ (ω : {ω // S.B.usable ω}) a' s',
    letI := S.memberTab
    let w := runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')
    StepsOff (machinePrograms images2752) (key a' s')
      (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω)
      (fun _ => 1) w.Keep
      (gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6))
      False (w.I ∨ L_ev ω.1 a' s') False (η_ev ω.1 a' s') point2752
      (xsA ω a' s') (yA ω a' s') (Q - 6) ∧
    (w.Keep →
      ¬ IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s' j) →
      (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
          (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
          (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) i =
        Run (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
        (xsA ω a' s') (yA ω a' s') →
      η_ev ω.1 a' s')
  h_links :
    (∑ ω, ∑ a', ∑ s', ind (L_ev ω a' s')) ≤
      ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (Q - 6 : ℕ) * floorQ ^ 2)
```

### 3.2 Exact Theorem Signatures of the 5 Modules

1. **`ReaderMaskAccepted2752.lean` (`4.5.7`, `1.1.1.13.4.8.3.1`)**:
```lean
/-- Any paid `ScanB` visit at the winning salt index picks `w.place m z`. -/
theorem place_eq_picked (w : Trial Empty) (hpt : w.P = point2752)
    (pair : Node × Node) (m : Message) (z : Signature size)
    (x : Paid) (hsk : x.sk = w.sk) (hh : x.h = w.h) (hm : x.m = m)
    (hroots : x.roots = pair) (hr : x.r = Signer.IssueWire.wire.salt z) :
    x.p = w.place m z

/-- Uniqueness of `pick` at the winning salt index discharges `hlive` from `w.kept (w.place m z)`. -/
theorem hlive_of_kept (w : Trial Empty) (hpt : w.P = point2752)
    (pair : Node × Node) (m : Message) (z : Signature size) (u : ℕ) (hu : u < 2 ^ 25)
    (hs : Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u)
    (kept : w.kept (w.place m z)) :
    ∀ p : Place, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p → held w.kept p

/-- Reached `paidSplit` failure (`FailedAt x row t`) places `x.p`'s stage-`f` address in the
    normalized failure set `F`, discharging `OpeningWinner.MaskExcludes` (`hexcl`). -/
theorem maskExcludes_of_stageFailure (w : Trial Empty) (accepted : P → Prop)
    (pair : Node × Node) (m : Message)
    (hstage : ∀ u p f, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
      evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
        (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
      ∀ v, addrEq f v p → ¬ held accepted v) :
    OpeningWinner.MaskExcludes w accepted pair m
```

2. **`Uniform2752NonceProducedAgreement2752.lean` (`4.5.4`, `5.7.2–4`)**:
```lean
/-- `s.Fits (domain a Q) w` for every usable triple `z = (ω.1, a', s')` on `S.rows`. -/
theorem fitted_of_direct
    (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _))
    (z : carrier S.rows Q (sites a Q) × Half × Half) (u : S.B.usable z.1) :
    letI := S.memberTab
    let mem := indexAt S.rows Q (sites a Q) S.back ⟨z.1, u⟩
    (sourceOfDirect S mem).Fits (domain a Q)
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) z)

/-- Discharges `IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)` on the shared `S.back`
    by composing `directFixed`, `fitted_of_direct`, `tracedOf` (`place_eq_picked`), `hlive_of_kept`,
    `h_act_sub`, `h_excl`, `h_catalog`, `h_prod`, and `CatalogMatch.issuedAt_of_routed`. -/
theorem issuedEvidence_of_direct
    (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _))
    (spec : ConcreteDirectSpec a Q low hi sel proj S) :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)
```

3. **`ReaderInstalledWalkGates2752.lean` (`4.5.6`, `1.1.1.13.4`)**:
```lean
/-- Canonical `GridData` and `Tf` extracted from `S.P` (`Template.draw`) so that
    `GD.Δ = S.B.layer` and `GD.gate Tf = S.B.gate` hold definitionally. -/
def installedGridData (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)) :
    GridData images2752.sizes Empty Supplier.Var {ω : S.P.space (Q - 6) // S.B.usable ω}

def installedTf (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _))
    (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) (a' s' : Half) :
    ShrincsGolf.Query → BitVec 256 :=
  (S.B.gate ω a' s').T

theorem installedGridData_Δ (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)) :
    (installedGridData S).Δ = S.B.layer

theorem installedGridData_gate (S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)) :
    (installedGridData S).gate (installedTf S) = S.B.gate

/-- Pointwise per-exterior `hKb` (`Catch C3`): sums `NonceTransfer.onBound` (when `B.usable ω`)
    or `NonceTransfer.offBound` (`119808 * 26 = 3115008`, when `¬ B.usable ω`) over `Half × Half`. -/
theorem drawCharge_at {Ω K V : Type} [Fintype Ω] {N : ℕ} {D : Finset ShrincsGolf.Query}
    (B : CappedGrid.Draw Ω K V N D)
    {T : P → Type} {C : Type}
    (π : ∀ p, Ω × Half × Half → T p) (issue : P → Ω × Half × Half → Prop)
    (copies : ∀ z, Nonce.CopyData B π issue C z) (ω : Ω) :
    let Kc := Population.places π (Nonce.marked π issue)
    119808 * (∑ a' : Half, ∑ s' : Half, Kc ω a' s') ≤
      (∑ a' : Half, ∑ s' : Half, Nonce.drawStars B ω a' s') +
      119808 * (∑ a' : Half, ∑ s' : Half, Nonce.drawMids B ω a' s') +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128 : ℕ) : ℚ) * ind (¬ B.usable ω)
```

4. **`ReaderInstalledLiveFees2752.lean` (`4.4.1–6`) & `ReaderInstalledSuffixBill2752.lean` (`4.4.7`, Final Assembly)**:
```lean
/-- Master Stage-4 theorem closing `RemainingReaderHypotheses` (`4.4` + `4.5`) on `S.P.space (Q - 6)`. -/
def remainingReaderHypotheses_of_spec
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidFocusedCalls (D := domain a Q) (bank a Q))).2.2.LiveLeaf
      (fun k => usable (F a Q k)) → Draw}
    {proj : TagLeafProjection (tg a Q sel).T.B}
    {S : ConcretePopulationSpec a Q sel (proj.panels (domain a Q) _)}
    (spec : ConcreteDirectSpec a Q low hi sel proj S) :
    RemainingReaderHypotheses a Q sel proj S
```

---

## 4. Stage 2b — Worked Transcription-Grade Paper Proofs (`4.5` and `4.4`)

### 4.1 Row `4.5`: `IssuedEvidence`, `GD`/`Tf`, `fits`, `hIL`, `so`, and `signal`

1. **Proof of `place_eq_picked` and `hlive_of_kept` (`ReaderMaskAccepted2752`)**:
   - Let `w : Trial Empty` have `hpt : w.P = point2752`, and let `x : Paid` satisfy `x.sk = w.sk`, `x.h = w.h`, `x.m = m`, `x.roots = pair`, and `x.r = Signer.IssueWire.wire.salt z`.
   - In `Paid`, `x.sel : selectPhys (mark x.roots) x.fs x.a = some x.p` gives `pick (mark pair) x.a = some x.p` by `(selectPhys_some x.sel).1`.
   - By `Paid.entry` and `_root_.Alias29.U2752.LogCap.answer_eq_ask w.sk m w.h x.i hi` (`hi : x.i < 2^25` from `x.scan.live.2`), `x.a = answer (tailEntry w.sk m) w.h x.i = w.h (Issued.SplitSalt.ask m (saltAt (tailEntry w.sk m) w.h x.i)) = w.h (Issued.SplitSalt.ask m x.r) = w.h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt z))`.
   - By `Draw2754P.read_pick` at `point2752` (`Uniform2752FinalPPoint2752.lean`), `pick (mark pair) y = some p` implies `(Draw2754P.read point2752 y.toFin).1 = p` (or its `Place` projection `held`), so `x.p = w.place m z`!
   - For `hlive_of_kept`: given `hs : Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h u` (`u < 2^25`) and `pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p`, the exact same `answer_eq_ask` + `read_pick` identity yields `held w.kept p ↔ w.kept (w.place m z)`, so `kept` immediately gives `held w.kept p`.

2. **Proof of `MaskExcludes` (`hexcl`, `4.5.7`) from `paidSplit`**:
   - At any salt trial `u < 2^25` where `pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p` and `evalWithAnswerFn w.h (visit w.sk m (saltAt ... u) (answer ... u) p) = Sum.inl f`:
   - In `SignLogA5Visit2752.launchVisit` / `R9aPaymentSplit2752.paidSplit`, `(stages x).outcome w.h p = Sum.inl f` splits into the 4 deterministic stages `f ∈ {.third, .second, .first, .owner}`:
     - `f = .third` (`ht2`): `(T.r3 w.h p).2.1 = false`, which depends only on the top address `p.2.2.2` and `w.h` on `Bank.book` (`CoeffAt` + `Ut₀`), placing `p.2.2.2` in the top failure set of `F a Q`;
     - `f = .second` (`ht1`): `r3 = true ∧ r2 = false`, placing `(p.2.2)` in the suffix failure set of `F a Q`;
     - `f = .first` (`ht0`): `r3 = true ∧ r2 = true ∧ r1 = false`, placing `p.2` in the branch failure set of `F a Q`;
     - `f = .owner`: `r3 = r2 = r1 = true ∧ (r0).2 = none`, which by normalized owner replay (under `Φ_S` quarter-base shift from `K1` `ReaderQuarterShift2752`) places `p` in the owner failure set of `F a Q`.
   - For any `v : Place` with `addrEq f v p` (`Uniform2752PhysPick.lean:17`), `v` shares the exact stage-`f` coordinate (`v.2.2.2 = p.2.2.2`, `v.2.2 = p.2.2`, `v.2 = p.2`, or `v = p`), so `v` also fails stage `f` in `F a Q = ¬ Census.keep`, giving `¬ held (S.d.accepted mem) v`, hence `decide (held (S.d.accepted mem) v) = false`.

3. **Proof of `ProducedAgreement` (`hprod`, `4.5.4` / `5.7.2–4`) and `IssuedEvidence`**:
   - Let `s := sourceOfDirect S mem` and `D := domain a Q`. Given two trials `w, v` with `fitW : s.Fits D w`, `fitV : s.Fits D v`, outputs `outW : ... = some z` (`keptW`), `outV : ... = some y` (`keptV`) at the same ticket `q = issuedKey w m z = issuedKey v n y`, and **traced** receipts `al : l.At s w m q z`, `br : r.At s v n q y` with `tl : l.Traced`, `tr : r.Traced`, and `sh : l.Shared r`:
   - We prove `l.Fields r` (`Uniform2752NonceReturnFields.lean:64`, all 8 fields covering the `144`-word `Reads.array` + `36` `siblings`, verified in Check 5 of `ReaderRemaining44_45Check2752.py`):
     1. **`saved` (`110` slots: `1, 4..47, 69..90, 91..111, 112..133`)**:
        - Upper mark slots `69..90` (`ht2`), `91..111` (`ht1`), `112..133` (`ht0`): `fitW.2.2.1` and `fitV.2.2.1` give `TopReplay.CoeffAt` against the common `s.raw`, fixing `Top.leaves`; `DirectGate.read` (`Uniform2752NonceDirectGate.lean`, enabled by `directFixed S.d (bank a Q) Q mem`) fixes non-chain tag-`0` cells; descending along the common `sh.place` (`l.x.p = r.x.p`) and `tl.1`/`tr.1` (`RingCut`) fixes the unique accepted child judge words and `MarkRead` triples `X(d, j)`.
        - Low guard & ring slots `1` and `4..47`: `Attached.seeds` (`fitW`/`fitV` gate attachment) + `readDeep` fix the `U` array at all degrees, and `sh.word` (`l.x.a = r.x.a`) fixes the FTS target digits, so `PaintedAt` along `Series` (`ReaderFieldsLow2752` / `ReaderFieldsSaved2752`) identifies saved slots `1` and `4..47`.
     2. **`bank` (`21` slots `48..68`)**: `DirectGate.offer` (`Uniform2752NonceDirectGate.lean`) + `pinnedRow` (`extraRecorded (S.d.cache mem)` in `Uniform2752NonceDirectCache.lean:58`, fixing F2!) force `w.h` and `v.h` to return the identical tag-`4` callback offer answers at the selected cut, hence identical base-54 displacements `53 - decoded a_offer j` for all `j < 21`.
     3. **`left`, `right`, `ring`, and `nonce`**: At the common owner `sh.place` and target from `ht0`, `tl.2.2` and `tr.2.2` (`AtSelection` across `ownerStop` prefixes) read the same member's quarter/half cache (`TreeEq` + `History.halfStored`/`quarterStored` at `+24/+32/+40` and `Unchanged` at `+48`).
     4. **`leaf` (`6` words) and `siblings` (`36` path words)**: Because `tl` and `tr` carry `Receipt.Traced` (`RingCut` + `Front` + `AtSelection`, fixing F3!), `l.r.o.val j` and `l.r.reads.leaf j` are bound to the actual `Payment.Search` completions on `(s.raw, s.menu)` rather than an unconstrained existential `Prior`, matching `r.r.o.val j` and `r.r.reads.leaf j` for every `j`.
   - For **`IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)`** (`ReaderInstalledRunGrid2752.lean:89`):
     - Fix `z = (ω₀, a', s')` with `u : S.B.usable ω₀`, let `ω := ⟨ω₀, u⟩`, `mem := indexAt S.rows Q (sites a Q) S.back ω`, `r := (S.rows mem).signing`, `d := (compiled S.rows Q mem).menu`, `h := extend D ∅ (MemberTab.tab mem)`, `w := runTrial S.rows Q (sites a Q) S.back (trials a Q) z`, and `s := sourceOfDirect S mem`.
     - Conjunct 1 (`r.selector = none`): holds by `rfl` from `directSource` (`Uniform2752NonceDirectCache.lean:69`).
     - Conjunct 2 (`r.IssuedAt d h w t`): `x := SignedRow.runMatch S.rows Q (sites a Q) S.back ω a' s' (trials a Q) (bank a Q) (directScan S.d (bank a Q) Q (sites a Q) S.back ω a' s') ... (messages a Q)` has exact type `r.Match s.menu s.hash w S.B ω a' s' s.seed`.
     - `fit : s.Fits D w` follows from `ReturnChoice.Source.fitted x (trialPoint ...) rfl (installedCoeff ...) ((activeTop act sign (directScan ...)))`!
     - `hdirect : DirectGate.Fixed s.menu` is `directFixed S.d (bank a Q) Q mem`; `hrows : r.rows = routedRows s D` is `spec.h_catalog mem`; `hpair : r.pair = s.pair` is `rfl`; `hsub : ∀ q, w.kept q → r.accepted q` is `x.active ▸ spec.h_act_sub mem`; `hexcl` is `spec.h_excl z u`; `htraced` is ` fun m z0 out kept => ReturnChoice.Source.tracedOf fit out (spec.h_excl z u m) (place_eq_picked w (trialPoint ...) s.pair m z0)`; and `hlive` is `hlive_of_kept w (trialPoint ...) r.pair`.
     - Applying `CatalogMatch.issuedAt_of_routed` (with the §2.3 Catch C1 signature) yields `r.IssuedAt d h w t`!

4. **Proof of `installedGridData` (`GD, Tf, hΔ, hgate`), `Trial` Lift (`x1, hX, hAct, fits, hIL`), and `so`/`signal`**:
   - **Why `GD : GridData` projects cleanly from `S.P`**: On `S.B = S.P.expanded (Q - 6) S.back = (S.P.draw (coinAt ...) S.back)`, for every `ω : {ω // S.B.usable ω}` and `(a', s') : Half × Half`, `S.B.gate ω a' s' = refill (S.P.gate ⟨ω.1.1, ω.2⟩ a' s') ω.1.2.1` (`SignLogInstalledGridTemplate2752.lean:61`). In `compiled S.rows Q`, every non-`(sk, T)` field of `S.P.gate ⟨ω.1.1, ω.2⟩ a' s'` (`Q, zavail, M, hid, vs, fi, vo, un, R, U, pl, bg, ho, hb, rs, us`) depends **only** on `mem = indexAt ... ω` (independent of `(a', s')` and unchanged by `refill`, which modifies only `T` and `place`!). Setting `GD` to read those fields from `S.B.gate ω 0 0` (with `GD.Δ := S.B.layer`) and `installedTf S ω a' s' := (S.B.gate ω a' s').T` makes `(GD.gate (installedTf S) ω a' s') = S.B.gate ω a' s'` by `ReaderGateP` extensionality (`rfl` on all data fields, `ProofIrrelevance` on `Prop` fields)!
   - **`Keep, Active, Fits, I, x1, hX, hAct, fits, hIL`**: Let `wOf (o, a', s') := runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')`. Set `Keep o a' s' := (wOf (o, a', s')).Keep`, `I o a' s' := (wOf (o, a', s')).I`, `Active ω a' s' := (wOf (ω.1, a', s')).Active` (`hAct` is `id`!), and `Fits ω a' s' i := (Keep ω.1 a' s' ∧ ¬ IGen ... ∧ ¬ ∃ j < Q - 6, gridIEP ... j) ∧ (real ... i = Run ... i → IsSign ... i → 3115008 ≤ i ∧ ∀ b < 3115008, Star ... (i - 3115008 + b))`.
     - Note `S.B.score a Q o a' s'` equals `ind ((wOf (o, a', s')).Keep)` on usable `o` (giving `hX : S.B.score a Q ω.1 a' s' ≤ ind (Keep ω.1 a' s')`) and `≤ 1` everywhere (`x1`).
     - By `SignedRow.grid` (`OnDraw (wOf (ω.1, a', s')) S.B ω a' s'`) + `scopeWalk` (identical rewrite to `Uniform2752ReaderAgreeStep2752.lean:94–118`), `(gridServiceP GD.Δ S.B.suffix ω, S.B.tree ω, S.B.labels ω, Q - 6)` equals `(w.p, w.tree, w.x, w.N)` and `real ... i` equals `real programs w.sk w.h w.p w.tree i`! Thus `CappedWriter.Trial.fits` (`ReaderWriterLaunch2752.lean:109`) gives `fits`, and `CappedWriter.Trial.hIL` (`line 114`) gives `hIL`!
   - **`y, xsA, yA, so, signal`**: Set `y := 0 : Answer`, `xsA := spec.xsA`, `yA := spec.yA`; `so` and `signal` are `(spec.h_release ω a' s').1` and `(spec.h_release ω a' s').2` (constructed directly from `VerifierRelease.release_pair` in `ReaderVerifierRelease2752.lean:136`).

---

### 4.2 Row `4.4`: `idle`, `hfee`, `hη`, `hD0..j0`, `eD`, `eM`, `eA`, `budget`, `hI_pop`, `hKb`, and `hL_pop`

1. **`fee`, `η`, `idle`, `hfee`, and `hη` (`ReaderInstalledSuffixBill2752`)**:
   - Define:
     ```lean
     def installedFee (ω : S.P.space (Q - 6)) (_a' _s' : Half) : ℚ :=
       if hu : S.B.usable ω then rowFee (spec.rowAt ⟨ω, hu⟩) (Q - 6) else 0
     def installedEta (ω : S.P.space (Q - 6)) (a' s' : Half) : Prop :=
       spec.η_ev ω a' s'
     ```
   - **`idle`**: Suppose `hnone : gridTag ... (ω, a', s') = none`. First, `spec.h_η_off (ω, a', s') hnone` gives `¬ installedEta ω a' s'`, so `ind (installedEta ω a' s') = 0`. Second, on any usable `ω`, `tagRow_fresh` on a live fresh row returns `some b` (`Carbon3ReaderHyp2Kernel.md` §2), so `gridTag ... (ω, a', s') = none` implies `¬ S.B.usable ω`; hence `dif_neg` gives `installedFee ω a' s' = 0`! (Equivalently, gate `installedFee` by `(gridTag ... (ω, a', s')).isSome ∧ S.B.usable ω`: on `gridTag = some b`, `S.idle_of_unusable` by contraposition proves `S.B.usable ω`!) Thus `installedFee + ind installedEta = 0`.
   - **`hfee` and `hη`**: Suppose `htag : gridTag ... i = some b`. By contraposition of `S.idle_of_unusable i` (`ReaderConcretePopulation2752.lean:383`), `hu : S.B.usable i.1` holds!
     - By `PhysicalTag.at_suffix` (`Uniform2752ReaderClock.lean:49`), `ServiceTag.tick_suffix` + `PhysicalTag.calm` (`Uniform2752ReaderCalm.lean:47, 79`), and `joinTape_tail Q (by omega) pref (S.B.suffix ⟨i.1, hu⟩)` (`ReaderSourceObservation2752.lean:77`, since `380724 ≤ Q ⇒ 6 ≤ Q`), after the `4` quiet `padding` startup asks (`i < 4`), step `4 + j` of `erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2^40) emptyCore` (with `otherBad := false`) runs `(a.panel.schemaAt u.2.1 (opening (config g) u.1 u.2.1)).service (S.B.suffix ⟨i.1, hu⟩)` on `S.B.tree ⟨i.1, hu⟩` and `Desk.labels = S.B.labels ⟨i.1, hu⟩`.
     - **Crucial use of Catch C1**: Because `Signing.digest` now filters by `held r.accepted` (`= ¬ productFail`, matching `u.2.1` from `obsHead`), `u.2.1 = r.digest d h` and `u.1 = starts r.salt`! Hence `a.panel.schemaAt u.2.1 (opening (config g) u.1 u.2.1) = schema (S.B.layer ⟨i.1, hu⟩)`!
     - Therefore at every suffix step `j : Fin (Q - 6)` (`(Q - 2) - 4 = Q - 6`), the snapshot classified by `s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)` is identical to `Run (gridServiceP S.B.layer S.B.suffix ⟨i.1, hu⟩) ... j`, giving `rowFee (spec.rowAt ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u` (`spec.h_suffix_fee`) and `installedEta i.1 i.2.1 i.2.2 → s.marked g u` (`spec.h_suffix_hit`).
     - Finally, `(ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (spec.h_suffix_fee b₀ b i hu htag))).trans (cast_sum_le ...)` (as in `ServiceTag.charge_bill`, `Uniform2752ReaderBill.lean:43`) proves `castQ (installedFee i.1 i.2.1 i.2.2) ≤ s.suffixFee u.2.2 (s.cleanCore g u)` (`hfee`), while `spec.h_suffix_hit` unfolds `s.marked g u` directly to `signal g ... ∨ s.suffixHit u.2.2 ...` (`hη`)!

2. **`D0..Jx`, `hD0..j0`, and `budget` (`ReaderInstalledLiveFees2752`)**:
   - Define on `ω : S.P.space (Q - 6)`, `a' s' : Half`:
     - `D0 ω a' s' := if hu : S.B.usable ω then ind (∃ i < Q - 6, HitDQ (GD.Δ ⟨ω, hu⟩) (S.B.labels ⟨ω, hu⟩) (S.B.tree ⟨ω, hu⟩) (S.B.suffix ⟨ω, hu⟩) (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i) else 0`;
     - `M ω a' s' := drawMids S.B ω a' s'` (`= middleCount ... (Q - 6)` on `S.B.usable ω`, `0` otherwise);
     - `A ω a' s' := if hu : S.B.usable ω then ind (∃ i < Q - 6, HitUp (GD.Δ ⟨ω, hu⟩) (S.B.labels ⟨ω, hu⟩) (S.B.tree ⟨ω, hu⟩) (S.B.suffix ⟨ω, hu⟩) (GD.U ⟨ω, hu⟩) i) else 0`;
     - `H0 ω _ _ := if hu : S.B.usable ω then liveH0 (spec.kindAt ⟨ω, hu⟩) (Q - 6) else 0`;
     - `Z ω _ _ := if hu : S.B.usable ω then liveZ (spec.kindAt ⟨ω, hu⟩) (Q - 6) else 0`;
     - `Hu ω _ _ := if hu : S.B.usable ω then liveHu (spec.kindAt ⟨ω, hu⟩) (Q - 6) else 0`;
     - `star ω a' s' := drawStars S.B ω a' s'`;
     - `Jx ω := if hu : S.B.usable ω then liveJ (spec.kindAt ⟨ω, hu⟩) (Q - 6) else 0`.
   - Then:
     - `hD0` and `hA` hold with equality (`dif_pos ω.2`, `le_rfl`)!
     - `hM` holds directly by **`ReaderResidual2752.ind_hitMid_le_middleCount`** (`line 59`), since `(GD.M ω, GD.hid ω) = ((S.B.gate ω a' s').M, (S.B.gate ω a' s').hid)`!
     - `hJ` is `dif_pos ω.2 ▸ spec.h_seed_le ω`.
     - `d0, m0, a0, z0, j0` hold by `ind_nonneg` and sums of `ind_nonneg` (`liveZ`, `liveJ`, `middleCount`).
     - **`budget`**: For `¬ S.B.usable ω`, every term on both sides is `0` (`0 ≤ 0`). For `hu : S.B.usable ω`, `Jx ω = liveJ`, `H0 = liveH0`, `Z = liveZ`, `Hu = liveHu`, and `star ω a' s' = drawStars S.B ω a' s' ≤ liveStar (spec.kindAt ⟨ω, hu⟩) (Q - 6)` (`spec.h_star_le`); multiplying by `0 ≤ floorQ` and applying **`ReaderLiveFees2752.budget_of_kinds`** (`(spec.kindAt ⟨ω, hu⟩) (spec.rowAt ⟨ω, hu⟩) (Q - 6) (spec.h_kind_row ⟨ω, hu⟩)`) gives `floorQ * Jx + H0 + readerGamma' * Z + Hu + floorQ * star ≤ rowFee (spec.rowAt ⟨ω, hu⟩) (Q - 6) = installedFee ω a' s'`!

3. **`eD`, `eM`, and `eA` (`ReaderInstalledLiveFees2752`)**:
   - Because `D0, H0, M, Z, A, Hu` are all `0` when `¬ S.B.usable ω`, `Fintype.sum_subtype_add_sum_subtype` reduces each triple sum over `S.P.space (Q - 6)` to `{ω // S.B.usable ω}`, where `spec.h_eD_fib` (`eD`), `spec.h_eM_fib` (`eM`), and `spec.h_eA_fib` (`eA`) close the three inequalities directly (each produced by reindexing `{ω // S.B.usable ω}` via `(S.P.link (Q - 6)).symm`, cancelling `Fintype.card (Tables D) * Fintype.card S.P.spare`, and applying `ReaderLiveFees2752.{fibre_hits, union_hits3}` on the pre-answer step snapshots as in `ReaderSuffixCharges2752.md` §§4–10).

4. **`Kc`, `hI_pop`, Per-`ω` `hKb`, and `hL_pop` (`ReaderInstalledWalkGates2752`)**:
   - Define `π` as the `PoolReadout` projection of `Uniform2752NoncePoolCount.lean:62` using `S.readout.index`, and `Kc := Population.places π (Nonce.marked π (clearIssue (runTrial S.rows Q (sites a Q) S.back (trials a Q))))`.
   - **`hI_pop`**: Apply **`SignedRow.countedPopulation`** (`Uniform2752NonceCounted.lean:72`) on `S.rows = directRows S.d (bank a Q)`, `Q`, `sites a Q`, `S.back` (**same `S.back`!**), `trials a Q`, `PoolReadout.{split, identity, shuffle, seed, cover, raw}`, `S.readout.index`, `bank a Q`, `messages a Q`, `directScan S.d (bank a Q) Q (sites a Q) S.back`, `PoolReadout.secret`, `S.readout.destinationAt`, `S.readout.secretAt`, `S.readout.commonCoins`, `spec.upper_basis`, `spec.h_upper_rows`, `directCache ... spec.h_direct_agree`, `spec.h_rank_ev`, **`issuedEvidence_of_direct S spec`** (from §4.1!), `lostMass (F a Q) (tg a Q sel).T`, and `S.count`! Project `.1` of `countedPopulation`: that is **verbatim `RemainingReaderHypotheses.hI_pop`**!
   - **Per-`ω` `hKb` (`drawCharge_at`, Catch C3)**: Inside `countedPopulation`, `cacheGrid` (`Uniform2752NonceCacheGrid.lean:51`) builds `RunGrid S.B ...`, from which `runCopies` (`Uniform2752NonceRunGrid.lean`) builds `copies : ∀ z, CopyData S.B π (clearIssue ...) C z`. At any fixed `ω : S.P.space (Q - 6)`:
     - **Case 1 (`hu : S.B.usable ω`)**: `ind (¬ S.B.usable ω) = 0`. For each `(a', s') : Half × Half`, `places_card` + `paidBound` (`Uniform2752NonceDrawCharge.lean:60` / `NonceTransfer.onBound`) gives `119808 * Kc ω a' s' ≤ drawStars S.B ω a' s' + 119808 * drawMids S.B ω a' s' = star ω a' s' + 119808 * M ω a' s'`. Summing over `a', s'` gives `hKb ω`!
     - **Case 2 (`hnu : ¬ S.B.usable ω`)**: `ind (¬ S.B.usable ω) = 1`, and `star ω a' s' = 0`, `M ω a' s' = 0`. For each `(a', s') : Half × Half`, `places_card` + `NonceTransfer.offBound` (`line 106`) gives `Kc ω a' s' ≤ 26 * 2^40`, so `119808 * Kc ω a' s' ≤ 119808 * 26 * 2^40 = 3115008 * 2^40`. Summing over `(a', s') : Fin (2^128) × Fin (2^128)` gives `119808 * ∑ a', ∑ s', Kc ω a' s' ≤ 3115008 * 2^40 * (2^128 * 2^128) * 1`, which is **verbatim `hKb ω`**!
   - **`hL_pop`**: Set `L := spec.L_ev`; `spec.h_links` (from **`ReaderPopSuppliers2752.hL_pop_of_preExchange`** on the product `LocalPool E D (Q - 6) = E × Tables D × Tp (Q - 6) ≃ (E × Tables D) × Tp (Q - 6)` with `N = Q - 6 ≤ Q - 2 ≤ 2^127` from `hi`) gives **verbatim `RemainingReaderHypotheses.hL_pop`**!

---

## 5. Stage 2a Verification Summary (`ReaderRemaining44_45Check2752.py`)

Running `python3 -B docs/reduction/scripts/ReaderRemaining44_45Check2752.py` (`SHA-256: 244d538bae0b190807963cf5b73f435c74eaa33f3ff239899fb546d1a3e427d2`) executes **`28,988` exact checks** (`0` failures):

| Check Suite | Exact Count | What Was Tested / Falsified |
|---|---:|---|
| **Check 1** (`Catch C1` & `4`-stage `MaskExcludes`) | `1,107` | Reproduces unpatched `Signing.digest` (`held d.active`) desynchronization against `erun` `optionsAt` (`25 / 81` 4-salt trajectories mismatch); verifies `100%` agreement under `held r.accepted` across all `81` 4-salt trajectories + `1,024` randomized `12`-step 4-stage `addrEq` `ScanB` runs |
| **Check 2** (`actionTable2752`, `LiveKind`, `budget`, `joinTape_tail`) | `1,025` | Exact `Fraction` check of `actionTable2752`, all `8` `LiveKind` charges (`charge_le_row`), `gamma_absorb` (`1/2^60 > 119808/2^128`), `joinTape_tail` (`Q ≥ 6`), and `1,000` `N`-step R6 classifier `budget`/`hfee` runs |
| **Check 3** (Upper digit ceilings & `fibre_hits`/`union_hits3`) | `121` | Verifies `(512, 992, 512, 412) ÷ 12` → ceilings `(43, 83, 43, 35)`, `2g + 1 ≤ 33` start rate `≤ rateP0`, and `100` finite live/dead grid `fibre_hits` + `union_hits3` runs |
| **Check 4** (`Catch C3` per-`ω` `hKb` & `hL_pop` scalar bounds) | `24,929` | Verifies `119808 * |Marks| ≤ |star| + 119808 * |mid|` across `24,915` `(PaidSign, Star, Mid)` configurations (`3115008 = 119808 * 26`), off-usable `3115008 * 2^40`, exact `h2_2752`/`h3_2752`, and `linked_scalar_bound` for `N ≤ 2^127` (plus falsification at `N = 2^128`) |
| **Check 5** (`ProducedAgreement` `144 + 36` fields & `F2`/`F3`) | `1,806` | Verifies `110` `savedSlot` + `34` dedicated slots = `144` `Reads.array` words + `36` siblings, reproduces `F2` (missing `DirectGate`) and `F3` (untraced `Receipt`) counterexamples, and verifies `routedRows_pack` uniqueness across `1,800` traced trials |
| **Check 6** (`#580/#587/#597/#605` `C2` repair & `D8` `usable_tag_of_perm`) | `514` | Verifies row-7 `2^71 * ((2^64 + 134) // 135)` capacity, `.sign` vs `.done` padding fee at `q = 5`, `{231, 0, 4, 255}` vs `{3}` low-byte disjointness, `128070 * 131 ≤ 2^24`, `D1` counted-fee `budgetLHS ≤ |A_suf| * floorQ`, and `D8` `usable_tag_of_perm` across all `S_4` permutations |
| **Total** | **`29,502` PASS** | **All checks pass deterministically in `< 1` s (measured)** |

---

## 6. Stage 3 — Worked Closure of Audit Items (`#580`, `#584`, `#587`) and `D1`, `D3`, `D4`, `D8`, `D9`

This section folds in [ReaderCommonDesk2752](ReaderCommonDesk2752.md) (`#580`), [ReaderRemainingAudit2752](ReaderRemainingAudit2752.md) (`#584`), [ReaderC2Repair2752](ReaderC2Repair2752.md) (`#587`), [ReaderC2Count2752](ReaderC2Count2752.md) (`#597`), [ReaderPinnedOwnerReads2752](ReaderPinnedOwnerReads2752.md) (`#598`), [ReaderDeskCases2752](ReaderDeskCases2752.md) (`#605`), and the five open Lean wiring points (`D1`, `D3`, `D4`, `D8`, `D9`) from `opus-g1`'s audit of `11a7f3a761`, reconciled against `origin/bramcohen/astra-w23-normalized` (`d288a6bc05`) and `origin/main` (`0e40629056`).

### 6.1 `D1` & `C2` Repair (`#580` + `#587` + `#597` + `#605`): Counted Suffix Fee `B i`, Common Row-7 Visible-Key Desk, `hfee`, and `hη`

1. **Correction of the §1.1 `defaultTagLeafProjection` zero-fee remark (`#584` bullet 2 & `#597` qualification)**:
   - In `ReaderService.act` (`src/Uniform2752ReaderService.lean`), framing and padding are checked **before** `desk.bid` is consulted. On any compiled tree beginning with `.sign` (remembering `#597` that `PhysicalTag.pad` wraps `.sign`, leaves `.done` unchanged, and recurses through `.ask`), at `q = Q - 2 = 5` (one suffix slot, `idx 0 = 4`), `PhysicalTag.tree` starts with `3,115,008` padding asks (`PhysicalTag.padCount = 3115008`). By `PhysicalTag.at_suffix`, `padding_unframed`, and equality to the clock query, `act` returns `blank 6`, and row `6` of `Uniform2752FinalPExtMeterRates` pays `floorQ > 0` even when `defaultTagLeafProjection` supplies a zero `desk.bid`.
   - Furthermore, as `#597` proves on the installed walk, let `A₀` be the installed-walk indices with an unframed ask that is padding or a cache miss: every index `i` with nonempty `r6Kind i` lies in `A₀` without any `UpShape` assumption (`First` is an uncached `Form`, unframed by `PlayerPathPolicy`; `Star` is padding; `HitMid`, decoded-quarter `HitDQ`, and `DeepEvent` have ring/deep low byte `231 ≠ 3`; `HitUp` lies in `Physical.upperData (actualUpper ...)` with `Physical.upper_low ∈ {0, 4}`, neither equal to frame byte `3` by `frame_eq`), giving `budgetLHS i ≤ floorQ * (A₀.card : ℚ)` directly from `installed_budget`, so `R.12.4` reduces to `A₀.card ≤ (A_suf b i).card` (which holds whenever the installed and posterior walks share ask queries and cache-presence bits through the last charged tick; padding itself has low byte `255 ∉ {0, 1, 2, 3, 4, 231}`, so `#605` proves `Menu.four` returns the common word `some (h padding)` for every history).
   - The true Catch `C2` requirement is **not** that `defaultTagLeafProjection` has zero suffix fee on padding, but that `RemainingReaderHypotheses` takes `(proj, S)` as parameters requiring a **joint construction** of `(proj, S)` with compatible visible-key marks, counted suffix fee domination, and tag replay (`R.12` + `R.13`).

2. **Exact `#587` + `#580` replacement for `fee`, `idle`, `budget`, `hfee`, and `hη` (leaving `RemainingReaderHypotheses` binders unchanged)**:
   - For `i = (ω, a', s') : ReaderCharge.PairGrid (S.P.space (Q - 6))`, define `B i : ℚ` to be **verbatim the left-hand side of `RemainingReaderHypotheses.budget`**:
     ```lean
     def budgetLHS (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) : ℚ :=
       floorQ * D0 i.1 i.2.1 i.2.2 + 2 ^ 68 * floorQ ^ 2 * M i.1 i.2.1 i.2.2 +
       floorQ * A i.1 i.2.1 i.2.2 + floorQ * star i.1 i.2.1 i.2.2 +
       floorQ * Jx i.1 i.2.1 i.2.2

     def fee (ω : S.P.space (Q - 6)) (a' s' : Half) : ℚ :=
       budgetLHS (ω, a', s')
     ```
     - **`budget`** holds unconditionally by **`le_rfl`** (`by intro ω a' s'; exact le_rfl`)!
     - **`idle`** (`gridTag ... i = none → fee i.1 i.2.1 i.2.2 = 0 ∧ ¬ η i.1 i.2.1 i.2.2`): when `hnone : gridTag ... i = none`, **`h_usable_tag i hnone`** (§6.3 / `D8`) proves `hnu : ¬ S.B.usable i.1`. On `¬ S.B.usable i.1`, each of `D0, M, A, star, Jx` is `0` by definition (`dif_neg hnu`, `drawMids` / `drawStars` off-usable zero lemmas), so `budgetLHS i = 0`, and `h_η_off i hnone` gives `¬ η i.1 i.2.1 i.2.2`.
   - Now fix `b₀, b : tg.T.B` and `i : PairGrid (S.P.space (Q - 6))` with `hi : gridTag ... i = some b`. Use the exact `let`-bindings `s, g, u` of `RemainingReaderHypotheses.{hfee, hη}` (`Uniform2752ReaderInputs2752.lean`). Let `C := (s.erun g u).1` and `c := { C with otherBad := false }`. At each suffix index `j : Fin ((Q - 2) - 4)` (`idx j = 4 + j.val`), inspect the actual `ReaderService.act` input for tick `u.2.2 c (idx j)`:
     - Let **`A_suf b i : Finset (Fin ((Q - 2) - 4))`** be the set of suffix indices `j` whose ask is **present and unframed**, and is either **padding** (`isPad = true`) or **uncached** (`∉ seen_j`).
     - Let **`V_suf b i ⊆ A_suf b i`** be the subset of suffix indices `j` whose ask is **present, unframed, non-padding, uncached, and not `Form`** (i.e. those ticks actually reaching `desk.bid` in `ReaderService.act`), and let `visKey b i j` be the visible key `(b, E_j, q_j)` seen by `desk.bid` after the actual stripping and proposal wrappers (`#580`, `#587`).
     - Fix **one common priced row-7 desk across all copies** (`#580`): for each visible key `k_vis = (b, E, q)`, fix one target answer set `L_vis k_vis : Finset (BitVec 256)` satisfying the exact `Priced` capacity bound
       ```lean
       ∀ k_vis, (L_vis k_vis).card ≤ 2 ^ 71 * ((2 ^ 64 + 134) / 135)
       ```
       (`= physicalCap 7 * 2^256`), and set `desk.bid k_vis := ⟨7, true, fun w => w ∈ L_vis k_vis⟩`.
     - Replace `h_suffix_fee` and `h_suffix_hit` in `ConcreteDirectSpec` by the two `#587` visible-history data fields (built by **`R.12.4`** and **`R.12.5`**):
       1. **`h_count_fee`** (`R.12.4` `balance_condition`):
          `∀ b i, gridTag ... i = some b → budgetLHS i ≤ ((A_suf b i).card : ℚ) * floorQ`
       2. **`h_vis_mark`** (`R.12.5` `mark_coverage`):
          `∀ b₀ b i, gridTag ... i = some b → η_ev i.1 i.2.1 i.2.2 → signal g C ∨ ∃ j ∈ V_suf b i, u.2.2 (idx j) ∈ L_vis (visKey b i j)`
   - **Worked Lean Proof of `hfee` from `h_count_fee`**:
     1. Unfold `s.rateSum g u` as `∑ j : Fin ((Q - 2) - 4), castQ (actRate j)`.
     2. Every summand `castQ (actRate j)` satisfies `0 ≤ castQ (actRate j)` because `ActionRate.Valid` gives `0 ≤ actRate j`.
     3. For every `j ∈ A_suf b i`, unfold `ReaderService.act`: the ask is present (`some ask`) and unframed (`framed = false`). If `isPad = true` (which precedes the cache check in `act`), `act` returns `blank 6`, whose rate in `actionTable2752` is `floorQ`. Otherwise `isPad = false` and `uncached` holds: if `ask` is `Form`, `act` returns `blank 6` (`rate = floorQ`); otherwise `j ∈ V_suf b i`, so `act` evaluates `desk.bid (visKey b i j) = ⟨7, true, ...⟩` with `1 ≤ e + 1`, returning row `7` (`rate = floorQ`). Thus `actRate j = floorQ` for every `j ∈ A_suf b i`.
     4. Restricting the nonnegative sum over `Finset.univ` to `A_suf b i` via `Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (A_suf b i))` gives
        `∑ j ∈ A_suf b i, castQ floorQ ≤ s.rateSum g u`.
     5. Rewrite `∑ j ∈ A_suf b i, castQ floorQ = castQ (((A_suf b i).card : ℚ) * floorQ)` by `Finset.sum_const`, `nsmul_eq_mul`, `castQ_mul`, and `castQ_natCast`, then compose with `castQ_mono (h_count_fee b i hi)` (`Short2755.Windows.castQ_mono`) to obtain `castQ (fee i.1 i.2.1 i.2.2) ≤ s.rateSum g u` (`hfee`), valid even if `(Q - 2) - 4 = 0`.
   - **Worked Lean Proof of `hη` from `h_vis_mark`**:
     1. Assume `hi : gridTag ... i = some b` and `hη_i : η_ev i.1 i.2.1 i.2.2`.
     2. Apply `h_vis_mark b₀ b i hi hη_i`.
     3. In branch `Or.inl hsig`: `s.marked g u` unfolds to `signal g C ∨ ∃ j, suffixHit c j`, so `Or.inl hsig` closes the goal immediately.
     4. In branch `Or.inr ⟨j, hjV, hmemL⟩`: `j ∈ V_suf b i` implies the `j`-th suffix tick on `c = { C with otherBad := false }` is present, unframed, non-padding, uncached, and non-`Form`, so `ReaderService.act` reaches `Bid.guard (desk.bid (visKey b i j))` on answer `w_j = u.2.2 (idx j)`. Because `(L_vis (visKey b i j)).card ≤ 2^71 * ((2^64 + 134) / 135)` (`R.12.3` `action_feasibility`), `Bid.guard` preserves the predicate `fun w => w ∈ L_vis (visKey b i j)` (`mark_of_bound`), returning `marked = true` on `w_j ∈ L_vis (visKey b i j)`. Thus `j` witnesses `suffixHit c j`, proving `s.marked g u` via `Or.inr ⟨j, ...⟩`.

---

### 6.2 `D3` & `D4` (`4.5` `IssuedEvidence`, `ProducedAgreement`, and `paidSplit` / `Wins` vs `Census.keep`)

Comparing `11a7f3a761:src/Uniform2752NonceProducedAgreement2752.lean` against `origin/bramcohen/astra-w23-normalized` (`d288a6bc05`) resolves both `D3` and `D4` cleanly:

1. **Primary Closure Route (`R.13.4.4`, already compiled zero-`sorry` on `astra-w23-normalized`)**:
   - In `src/Uniform2752NonceWinnerInstallation.lean`, `src/Uniform2752NoncePrefixIssued.lean`, `src/Uniform2752NonceReachedTransfer.lean`, and `src/Uniform2752NonceWinnerEvidence.lean` (`d288a6bc05`), `astra-w23` **already proves `IssuedEvidence` with zero `ProducedAgreement` (`D3`) and zero `hzero` (`D4`) hypotheses**:
     ```lean
     theorem issuedEvidence_winner (messages : ∀ r m, msg r m ∈ D) :
       IssuedEvidence
         (paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q)
         Q sites back inside
     ```
   - How `issuedEvidence_winner` eliminates the two `#584` bullet-4 concerns:
     - *No unreached `Fits` comparison needed (`D3`)*: `issuedEvidence_of_prefixMask` (`Uniform2752NoncePrefixIssued.lean:59`) constructs `reach : s.Reached D w m y := ⟨fit, ⟨n, k, es, rel, ag, act, node⟩, out, kept⟩` and applies **`(orderedCatalog d F₀ hb Q t start reach).pack`**, which compares receipts **only on `Reached` executions** using `reachedStart_offer` (`R.5.4.3.3.7` / `R.9.3`), never on arbitrary unreached `s.Fits D w` trials!
     - *Prefix mask directly from `ReachedReplay` (`D4` inside `4.5`)*: `reachedReplay_offer input d f hb Q t` proves `s.ReachedReplay D`, and `ReachedReplay.prefixMask` (`Uniform2752NonceReachedReplay.lean:47`) proves `s.PrefixMask D (s.Wins D)`, which feeds `reach.prefixOpening` directly on `winnerAccepted = s.Wins D`!
   - *(Note: per lead hold instruction `20270101T211141Z`, we do not modify `winnerData` or `installedGate` Lean modules while `g6r7`/`astra-w22` finalize `R.12`; `S.rows` simply instantiates to the concrete rows built by `R.12` / `R.13.4.4`.)*

2. **Cross-Layer Mask Alignment (`C1` / `#584` bullet 1 / `D4` `hzero` between `s.Wins D` and `Census.keep`)**:
   - In `4.4`, `optionsAt` filters tag openings by `¬ productFail (L2752 D) (W2752 ...) = Census.keep a b c d`.
   - When `proj` and `S` are built jointly (`R.12.1` `key_tree_opening_id` + `#573` + `#580`), step-level opening equivalence between `decoderP point2752 (quietScan carry) f y` (`4.4` `erun`) and `pick (mark pair) y` filtered by `held r.accepted` (`4.5` `Signing.digest`) requires:
     - **If `r.accepted := Census.keep a b c d` (via `ReaderMaskAccepted2752.maskExcludes_of_census`)**: `D4` asks for
       ```lean
       hzero : ∀ u p f, pick (mark pair) (answer (tailEntry w.sk m) w.h u) = some p →
         evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h u)
           (answer (tailEntry w.sk m) w.h u) p) = Sum.inl f →
         inFailureSet a b c d f p
       ```
       *Worked reduction of `hzero`*: By `paidSplit` (`src/Uniform2752NonceRetryPaidSplit.lean`), `evalWithAnswerFn w.h (visit w.sk m r_u a_u p) = Sum.inl f` holds iff the deterministic stage-`f` loop (`f = .third` `ht2` at `p.2.2.2`, `.second` `ht1` outer at `p.2.2`, `.first` `ht1` inner at `p.2`, or `.owner` at `p`) finishes its bounded table scan on `w.h` with `0` hits. On any usable reached execution `w = runTrial S.rows Q (sites a Q) S.back (trials a Q) z` mapped to tag row `e = matchedPerm2752 ... (gridRow ... z.1)` (`K2`), every stage-`f` query lies in `D = domain a Q` (`Bank.book ⊆ D` + `sites` + `trials`) and is unframed/non-quarter, so by `#580` ("Response fields that can be fixed before solving the clauses") `w.h` agrees on those stage-`f` queries with the tag table `x`, on which `0` stage-`f` hits is definitionally `productFail` at stage `f`, i.e. `inFailureSet a b c d f p`!
     - **If `r.accepted := s.Wins D` (via `winnerData` / `R.13.4.4`)**: `4.5` `IssuedEvidence` holds unconditionally by `issuedEvidence_winner`, and `R.12.1` (`ReaderTagLeafProjection2752.key_tree_opening_id`) supplies the exact visible-key opening agreement (`PrefixMask` + `DispatchCuts` at the actual observed message words `y`, `#580` "Limits of the conclusion") without equating `s.Wins D` to `Census.keep` off the observed words!

3. **Direct Worked Reduction of `D3` (`ProducedAgreement`, if `issuedEvidence_of_direct` is called instead of `issuedEvidence_winner`)**:
   - In `src/Uniform2752NonceProduced.lean:64–86`, `Receipt.Comparisons.fields : l.Comparisons r → l.Fields r` already reduces `ProducedAgreement` to `11` component equalities (`first`, `low`, `upper₀`, `upper₁`, `upper₂`, `left`, `right`, `bank`, `ring`, `layer`, `siblings`) for `l.At s w m q z`, `r.At s v n q y`, `Traced l`, `Traced r`, `l.Shared r` at `q = issuedKey w m z = issuedKey v n y`:
     1. Apply **`Receipt.At.orders`** (`src/ReaderReceiptOrders2752.lean`, **`R.13.8.2`**, compiled & audited `SOUND` @ `e6291aba1d`) to `l.At` and `r.At`: yields `PaidOrder l.x ∧ PaidOrder r.x ∧ l.Shared r ∧ l.x.rowIndex = r.x.rowIndex`.
     2. From `s.Fits D w` and `s.Fits D v` (`directFixed`), `s.menu` satisfies `DirectGate.Fixed s.menu`, pinning `upper₀` (`69..90`), `upper₁` (`91..111`), `upper₂` (`112..133`), `bank`, and `ring` to `s.seed` and `s.hash` on `D`.
     3. From `Traced l` and `Traced r` (`Search ... .x10 = 1` across all 4 `Attached.Layer`s) at equal `q = issuedKey w m z = issuedKey v n y` and equal `rowIndex`, deterministic lookup in `s.hash` on `D` pins `layer` (`nonce j`, `leaf j`), `left`, `right`, `first` (`saved 1`), `low` (`saved 4..47`), and the 36 Merkle `siblings` (`o.val j`), constructing `l.Comparisons r` and hence `l.Fields r` via `Receipt.Comparisons.fields`.

---

### 6.3 `D8` — Proof That `h_usable_tag` Cannot Be Dropped by Gating `fee`, Plus 6-Line Lean Proof

1. **Mathematical proof that gating `fee` by `(gridTag i).isSome` *cannot* eliminate `h_usable_tag`**:
   - Suppose we defined `fee ω a' s' := if (gridTag ... (ω, a', s')).isSome then budgetLHS (ω, a', s') else 0` and tried to omit `h_usable_tag : gridTag ... i = none → ¬ S.B.usable i.1`.
   - Then `idle` (`gridTag ... i = none → fee = 0 ∧ ¬ η`) holds trivially on `fee`.
   - **However, `RemainingReaderHypotheses.budget` (`Uniform2752ReaderInputs2752.lean`) has NO `gridTag.isSome` guard**: it requires `budgetLHS (ω, a', s') ≤ fee ω a' s'` for **all** `(ω, a', s')`!
   - On any usable `ω` (`hu : S.B.usable ω`) whose compiled walk executes `.sign` (`PhysicalTag.pad` wraps every `.sign` node with `3,115,008` `Star` padding asks, `#597` — and more generally on any usable `(ω, a', s')` with at least one charged step among `D0, M, A, star, Jx`), `star ω a' s' = drawStars S.B ω a' s' ≥ 3115008`. Because `D0, M, A, Jx ≥ 0` and `floorQ = (1 : ℚ) / 2^128 > 0`,
     $$0 \;<\; 3{,}115{,}008 \cdot \mathrm{floorQ} \;\le\; \mathrm{budgetLHS}(\omega, a', s').$$
   - If `gridTag ... (ω, a', s') = none` ever occurred on such a usable `ω`, then `idle` would force `fee ω a' s' = 0` while `budget` forces `0 < 3115008 * floorQ ≤ fee ω a' s'`, an immediate contradiction! And our 6-line `usable_tag_of_perm` proof below establishes `h_usable_tag` unconditionally for **every** `S.B.tree` (even `.done`) without inspecting the walk at all.

2. **Exact 6-line zero-`sorry` Lean proof of `usable_tag_of_perm` (discharging `h_usable_tag` from `K2` + `R.13.2.2`)**:
   In `src/ReaderConcreteKernel2752.lean` (right below `idle_of_perm` at line 42), `h_usable_tag` is the exact dual of `idle_of_perm`:
   ```lean
   theorem usable_tag_of_perm {K V : Type} [Nonempty R']
       (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × R')))
       (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R')) D (Q - 6) → Half → Half → Tables D)
       (tagRow_fresh : Rows T a D R' → Option T.B)
       (hlive : ∀ e, fresh' e = true → (tagRow_fresh e).isSome = true)
       (i : PairGrid (P.space (Q - 6)))
       (hnone : gridTag T a D Q R' P (tagRow_of_perm F T a D R' fresh' same' tagRow_fresh) i = none) :
       ¬ (P.expanded (Q - 6) back).usable i.1 := by
     intro hu
     have hfr : fresh' (matchedPerm2752 F T a D R' fresh' same' (gridRow T a D Q R' P i.1)) = true := by
       rw [(matchedPerm2752_spec F T a D R' fresh' same' (gridRow T a D Q R' P i.1)).2, oldEligible]
       exact decide_eq_true hu
     have hsome := hlive _ hfr
     change (gridTag T a D Q R' P (tagRow_of_perm F T a D R' fresh' same' tagRow_fresh) i).isSome = true at hsome
     rw [hnone] at hsome
     cases hsome
   ```
   On the concrete `tagRow_fresh` built by **`R.13.2.2`** (`ReaderConcreteKernel2752.posterior_kernel_same_and_rows` / `ReaderConcretePopulation2752.freshRowCount`), `tagRow_fresh e` returns `some b` on every `fresh' e = true` row and `none` on `fresh' e = false`, so `hlive` holds by `rfl` / `if_pos`!

---

### 6.4 `D9` — Complete Classification of Every `ConcreteDirectSpec` Field: `(i)` Proved Here vs `(ii)` Builder Input With Exact `CHECKLIST.md` Leaf

Every field of `ConcreteDirectSpec` (`11a7f3a761:src/ReaderInstalledSuffixBill2752.lean:160–275`, updated with `#587` in §6.1) falls into either **`(i)` proved directly / eliminated by compiled theorems** or **`(ii)` a legitimate concrete builder obligation owned by a named `docs/lean/CHECKLIST.md` leaf**:

| Field in `ConcreteDirectSpec` | Class | Exact Status / Owning `docs/lean/CHECKLIST.md` Leaf |
|---|---|---|
| `h_catalog`, `h_act_sub`, `h_excl`, `h_prod` (feeding `issuedEvidence_of_direct`) | **`(i)` Eliminated / Proved** on `winnerData` (`(ii)` mask bridge in `R.12.1`) | **`R.13.4.4`** (`Uniform2752NonceWinnerEvidence.winnerEvidence`, `astra-w23` @ `d288a6bc05`, zero-`sorry` compiled) proves `IssuedEvidence` directly via `issuedEvidence_of_prefixMask` + `reachedReplay_offer` + `orderedCatalog` without `h_prod` (`D3`) or `hzero` (`D4`); visible-key opening alignment between `4.4` and `4.5` is **`R.12.1`** (`ReaderTagLeafProjection2752.key_tree_opening_id`, `astra-w22`). If `issuedEvidence_of_direct` is used directly, `h_catalog` is `rfl`, `h_prod` reduces to **`R.13.8.2`** (`ReaderReceiptOrders2752.Receipt.At.orders`) + `Receipt.Comparisons.fields`, and `h_excl` reduces via `maskExcludes_of_census` (`R.13.4.2`) to `paidSplit` + `#580` read agreement (`§6.2`). |
| `h_usable_tag` (`gridTag i = none → ¬ S.B.usable i.1`) | **`(i)` Proved** (6 lines in §6.3) | Proved directly by `usable_tag_of_perm` (§6.3) from `K2` `matchedPerm2752_spec` (`ReaderConcreteKernel2752.lean`) + `hlive : fresh' e = true → (tagRow_fresh e).isSome` from **`R.13.2.2`** (`ReaderConcreteKernel2752.posterior_kernel_same_and_rows`, `astra-w21`). |
| `h_η_off` (`gridTag i = none → ¬ η_ev i.1 i.2.1 i.2.2`) | **`(i)` Proved** (by definition of `η_ev`) | Define `η_ev ω a' s' := ∃ hu : S.B.usable ω, η_usable ⟨ω, hu⟩ a' s'`; when `gridTag i = none`, `usable_tag_of_perm` gives `¬ S.B.usable i.1`, so `¬ η_ev i.1 i.2.1 i.2.2` holds in 2 lines (`rintro ⟨hu, _⟩; exact h_usable_tag i hnone hu`). |
| `budget` & `idle` (on `fee := budgetLHS`) | **`(i)` Proved** (`le_rfl` & `h_usable_tag`) | Setting `fee ω a' s' := budgetLHS (ω, a', s')` (§6.1 / `#587`) makes `budget` hold by **`le_rfl`** (`R.13.5.2` `ReaderInstalledLiveFees2752.installed_budget`) and `idle` hold by `h_usable_tag` + `h_η_off`. |
| `GD`, `Tf`, `hΔ`, `hgate`, `x1`, `hX`, `fits`, `hIL`, per-`ω` `hKb` (`drawCharge_at`) | **`(i)` Proved** (unconditional in `11a7f3a761`) | **`R.13.5.1`** (`ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates`, `neon-3`, zero open premises) + Catch `C3` `drawCharge_at` (`#584` bullet 3: `SOUND`). |
| `h_direct_agree`, `upper_basis`, `h_upper_rows`, `h_rank_ev` (feeding `countedPopulation` → `hI_pop` & `CopyData` → `hKb`) | **`(ii)` Builder Input** | **`R.13.7`** (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`, owner: `neon-2`), consuming **`R.14.1`** (`ReaderMenuMaskStable2752.concrete_columnLaw`, `astra-w21`; note `#598` `pinned f` chooses constant-zero `one`/`two` before `offerInputs` so layer-6 `f₁.one`/`f₁.two` member invariance is `rfl`) and **`R.14.2`** (`ConcretePopulationSpec.back_phys_and_readout`, `neon-2`, audited `SOUND`). |
| `kindAt`, `rowAt`, `h_kind_row`, `h_seed_le`, `h_star_le`, `h_eD_fib`, `h_eM_fib`, `h_eA_fib` (8-kind step classifier, seed/star counts, and usable-fibre hit bounds `eD, eM, eA`) | **`(ii)` Builder Input** | **`R.13.6.1`** (`ReaderRowCharges2752.hit_dq_mid_up_j_bounds`, owner: `neon-1`) and **`R.13.6.2`** (`ReaderRowCharges2752.mass_transfer_and_pointwise_budget`, owner: `neon-1`). |
| `h_count_fee` (`budgetLHS i ≤ (A_suf b i).card * floorQ`, `#587` replacement for `h_suffix_fee`) | **`(ii)` Joint `(proj, S)` Builder Input** (with `(i)` `hfee` deduction proved in §6.1) | **`R.12.2`** (`pw_consistency`), **`R.12.3`** (`action_feasibility`), and **`R.12.4`** (`ReaderTagLeafProjection2752.balance_condition`, owner: `astra-w22`, `g6r7` math `#580`/`#587`). Once `h_count_fee` is supplied by `R.12.4`, §6.1 proves `hfee` in 12 lines of Lean. |
| `h_vis_mark` (`η_ev i → signal g C ∨ ∃ j ∈ V_suf b i, u.2.2 (idx j) ∈ L_vis (visKey b i j)`, `#587` replacement for `h_suffix_hit`) | **`(ii)` Joint `(proj, S)` Builder Input** (with `(i)` `hη` deduction proved in §6.1) | **`R.12.3`** (`action_feasibility`: `card (L_vis k) ≤ 2^71 * ((2^64 + 134) / 135)`) and **`R.12.5`** (`ReaderTagLeafProjection2752.mark_coverage`, owner: `astra-w22`, `g6r7` math `#580`/`#587`), assembled in **`R.12.ASM`** (`installed_source_and_projection`). Once `h_vis_mark` is supplied by `R.12.5`, §6.1 proves `hη` in 10 lines of Lean. |
| `xsA`, `yA`, `η_ev`, `h_release` (`StepsOff` + `Scan2754P.event → η_ev` feeding `so` and `signal`) | **`(ii)` Builder Input** | **`R.13.7`** (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`, owner: `neon-2`, wiring `Uniform2752NonceWinnerRelease` / `VerifierRelease` on `S.rows`) + **`R.9.3.C`** (`Uniform2752NoncePaidInactive.paidInactiveSuccess`, `astra-w23`, audited `SOUND` @ `d288a6bc05`). |
| `L_ev`, `h_links` (verifier link collision bound feeding `hL_pop`) | **`(i)` Reduced to `ReaderPopSuppliers2752.hL_pop_of_preExchange` / `(ii)` Wired in `R.13.7`** | **`R.13.7`** (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`, owner: `neon-2`), applying `ReaderPopSuppliers2752.hL_pop_of_preExchange` on `LocalPool E D (Q - 6) ≃ (E × Tables D) × Tp (Q - 6)` with `Q - 6 ≤ Q - 2 ≤ 2^127` (`hi`). |
