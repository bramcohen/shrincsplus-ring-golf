# Audit of `astra-w23-normalized` (`R.5.4.3.3.7`, `R.9.3.B`, `R.9.3.C`, `R.13.4.4`, `R.13.7`), `Across` / Non-Tip Carry Paths, and Corrected `W3` / `H`-Completion Congruence Stack for `R.14.1`

Audited branches and commits:
- `origin/bramcohen/astra-w23-normalized`:
  * Three initial papers requested by `primary`: `NonceOfferObservation2752.md` (`3d84501ce4`), `NonceTrackedSides2752.md` (`5c051b67b9`), `NonceTrackedTip2752.md` (`1a3a3b264d`)
  * Intermediate heads `17882727c0`, `0f5a48fede`, `f18f98d6b4`, and live head **`d288a6bc0586c0efe3b60fb9cb03879354ca5bbe`** (`79` new/modified Lean modules over `7a34c2691b`, `7,329` Lean LoC)
- Base merge parent: `origin/bramcohen/opus-g1-replay-main` @ `f758f0550e` → `7ee9110192` → `7d137fab70` → **`7a34c2691b86de831f099b6d6bb41fda113512c4`**
- Referee & closure notes integrated in this corrected Stage 2 version:
  * `origin/main:docs/reduction/ReaderSearchPublicAudit2752.md` (`g6r7` verdict on `W3` and `H`-completion repair)
  * `NonceAwayEligibility2752.md` (`2f97c29e66`), `NoncePublicClosure2752.md` (`ff947baf6f`), `NonceOverlayCarry2752.md` (`7eb999adb9`), and `NonceOverlayCache2752.md` (`452a0bda56`)
  * Downstream consumer: `origin/bramcohen/astra-w21-r14-column` @ `b6b1977a0a` (`R.14.1` `ConcretePopulationSpec.shifted_live`, Layer L6)

---

## Stage 1 — Audit Verdict on `astra-w23-normalized`, `higher` Caveat Confirmation, Pre-VM Compile Status, and `R.14.1` / `R.13.7` Bridge

### 1. Executive Status & Audit Verdict on `astra-w23`'s Papers and Lean Modules

Up through `d288a6bc05`, `astra-w23` completed the papers and `79` new/modified Lean modules (`7,329` LoC) discharging:
- `R.5.4.3.3.7` (`Uniform2752NonceNormalizedStart.deterministic_normalized_observation`),
- `R.9.3.B` (`Uniform2752NoncePaidInactive.offered_to_eligiblePaid`),
- `R.9.3.C` (`Uniform2752NoncePaidInactive.paidInactiveSuccess`),
- `R.13.4.4` (`Uniform2752NonceWinnerEvidence.reachedReplay_offer` / `winnerEvidence`),
- `R.13.7` (`Uniform2752NonceWinnerRanks.winnerAgreement`, `winnerRankEvidence`, `winnerDraw`, `winnerUpperRows`), and
- `R.14.1` Layer L6 overlay helpers (`Uniform2752NonceCarryCongruence`, `OverlayCarry`, `OverlayScan`, `OverlayRoot`, `OverlayRanks`, `OverlayObservation`).

We audited all `79` Lean files line-by-line (verified programmatically by Suite `G1` of `tools/falsify_r54_goodat_upgrade.py`):
- **Hygiene & kernel checks on all `79` `.lean` files**: **`0` forbidden keywords** (`0` `sorry`, `0` `admit`, `0` `axiom`, `0` `skipKernelTC`, `0` `unsafe`/`extern`/`implemented_by`), `#print axioms` present in `79/79` files, and all `79` modules registered in `lakefile.toml`.
- **Proof-logic verdict**: **`SOUND` across all layers** (including unmodified `DirectGate.Direct` in `EligiblePaid`, per the corrected `W3` analysis in §3 and §5 below):
  1. **`higher` & `checkedNone` Caveat Confirmed (`NonceOfferObservation2752.md` + `src/Uniform2752NoncePaidInactive.lean:44–103`)**:
     - In `src/Uniform2752NonceCheckedObservation.lean:62`, `Ordered.checkedNone (off : ¬ first zeroExit h b ∨ ¬ U)` forces `checked p h b U A = none`. Setting `f.higher := fun _ _ => False` sets `U = False`, making `Ordered.observed p z h b False = none` on `100%` of inactive offered witnesses (`4,096/4,096` configurations in Suite `G2`).
     - `offerInputs input f` (`PaidInactive.lean:44`) sets `start t p := ownerStartAt input p (offerCarry t p)` and `higher t p := ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x`. Then `(offerInputs input f).withCarry input offerCarry = offerInputs input f` holds by **`rfl`**, `offered_to_eligiblePaid` extracts `EligiblePaid` directly from `ReturnedOffer.cut` without a post-ring `Receipt`, and `offerCarry_eq` (`EligiblePaid.carry`) reconciles `(offerCarry t x.p).val = (Payment.result x .ht0).2.2` regardless of which `Paid` witness `Classical.choose` picks.
  2. **`NonceTrackedSides2752` (`5c051b67b9`, `TrackedSide.lean` .. `TrackedSides.lean`) — `SOUND`**:
     - Cold quarters use `TrackedSide.arm` (`258` `InsertCalls` + `11` turn = `269` steps, `1` credit of `243`, net `26`); hot quarters take `11` dry steps. `linkBothTracked` lifts `j = 0` along `N ⊆ M` via `GoodAt.mono` before `GoodAt.trans`, using `20 ≤ halfSlot.2` vs `quarterSlot.2 < 20`. Cold halves (`263` steps = `20` net) + `12 + 4` `Probe` wrapper give `turnTracked ≤ 88 + credit L - credit M` per side and `bothTracked ≤ 176 + credit L - credit M`.
  3. **`NonceTrackedTip2752` (`1a3a3b264d`, `TrackedRoot.lean` .. `TrackedTip.lean`) — `SOUND`**:
     - `Sides.runTracked` adds dry `Probe.setup` (`29`) and `GoodAt.singleton` via `Ordered.publicRoot` (`50`), bounded by `255 + credit L - credit M`. `Append.commitPairTracked` (`≤ 9 + 7 * n`, with `pass = s.getReg .x7 = 0` keeping `resumePC` outside `Issue.OwnerExit.windows`) yields `Append.runTracked ≤ 264 + 7 * n + credit L - credit M`.
  4. **`Across` Carry Paths (`TrackBudget`) & Non-Tip Owner Walks (`PublicWalk`) — `SOUND`**:
     - `PublicWalk` (`PublicWalk.lean:22`) decouples left/right step counts (`∃ i ≤ n, good …` and `∃ j ≤ n, ∀ K, GoodAt p g K t v j`) while enforcing `StableWords` (`slots` and `credit` unchanged). Deep joins (`Sound.publicMatch`, `7 * c j + 55`) and child joins (`ContextFor.publicChild`, `42`) emit `GoodAt.singleton` via `Ordered.publicJoin`.
     - `TrackCut` (`TrackBudget.lean:18`) indexes `.seek`/`.fresh` by `C : Finset (Slot h)` and attaches `GoodAt x.p g (Hot u) t v j` to `Back x.caller _ 1` (`≤ 84845`); `ReturnedOffer.trackedReturn` (`NormalizedStart.lean:21`) rules out `Back _ _ 0` via `exitUnique` (`x10 = 1 ≠ 0`).
  5. **`OneSidedSearch` / `OneSidedRing` / `FirstBackground` / `ObservedOffer` / `ReachedTransfer` / `WinnerEvidence` / `AwayEligibility` / `OfferAgreement` / `WinnerRanks` — `SOUND`**:
     - Transports `EligiblePaid` and `.ht0` carry to `FirstTrial` witnesses (`Reached.firstRing` and `EligiblePaid.moveAway`), extracts `HasOffer` via `observedOffer`, and proves `winnerAgreement` (`DirectAgreement`) via `orderedAfterCatalog = rfl`.

---

### 2. Pre-VM Compile Blockers Flagged in Stage 1 — Resolution Status on `d288a6bc05`

All three `f758f0550e` pre-VM compile blockers caught in our earlier Stage 1/2 audits (`B1` `t.val.2.2.1` in `DirectCache.lean:140` and `MarkedPair.lean:62,66`; `B2` `DirectData.accepted` & `winnerData.accepted`; `B3` missing `[MemberTab]` binders across `21` base modules + `PoolFields`/`PoolScope`/`TopPopulation`) have now been **resolved** on `d288a6bc05` (`7ee9110192`, `7d137fab70`, `12d6ccc9c1`, `384454b199`, `7a34c2691b`, `46c6aaf3a1`), verified by Suite `G1`.
- **Checklist Target Paths for `neon-2` (`Trap W2`)**:
  * **`R.5.4.3.3.7`** → `Uniform2752NonceNormalizedStart.deterministic_normalized_observation`
  * **`R.9.3.B`** → `Uniform2752NoncePaidInactive.offered_to_eligiblePaid`
  * **`R.9.3.C`** → `Uniform2752NoncePaidInactive.paidInactiveSuccess`
  * **`R.13.4.4`** → `Uniform2752NonceWinnerEvidence.reachedReplay_offer` / `winnerEvidence`
  * **`R.13.7`** → `Uniform2752NonceWinnerRanks.winnerAgreement` / `winnerRankEvidence`

---

### 3. Corrected `W3` Analysis (`ReaderSearchPublicAudit2752.md`): Fixed-Witness vs Existential Witness Transport

Keep `EligiblePaid`'s unmodified `DirectGate.Direct` conjunct (`∀ q, DirectGate.Direct q → x.h q = h q` in `src/Uniform2752NonceMemberCarry.lean:66`). Distinguishing **fixed-witness** invariance (`R.14.1`) from **existential** witness transport (`R.13.7`) makes both mechanisms completely transparent:

1. **`R.14.1` (`overlay A (MemberTab.tab t) z` off `freeP`) — Fixed-Witness Equivalence**:
   - Under `directFixed`, every `DirectGate.Direct` query and every scheduled chain query (`cls q = some i`) lies in `D \ freeP`. Via the auxiliary completion `H` (§5.1 / §7.1), `g` and `h` agree on **all** scheduled chain queries and **all** `DirectGate.Direct` queries, so **`EligiblePaid raw h x ↔ EligiblePaid raw g x` holds for the exact same `x : Paid`** (`NonceOverlayCarry2752.md`).
2. **`R.13.7` (`DirectAgreement` under `∀ q ∈ D, Away p₀ q → (tr y).h q = (tr z).h q`) — Existential Witness Transport (`EligiblePaid.moveAway`)**:
   - **Why a *fixed* `x : Paid` does not transfer**: An owner offer/ring/root packet `q_off` at place `p₀` satisfies `DirectGate.Direct q_off` and `row2752 q_off = some (.leaf p₀)` (`¬ Away p₀ q_off`), so `h := ordinaryHash s` and `g := ordinaryHash t` can differ at `q_off`. A fixed run `x : Paid` with `x.h = h` then fails `x.h q_off = g q_off`.
   - **Why `F₀.higher` and `offerCarry` (`DirectAgreement`) *DO* transfer with unmodified `DirectGate.Direct`**: `F₀.higher` (`∃ x : Paid, x.p = r ∧ EligiblePaid raw _ x`) and `offerCarry` quantify existentially over `Paid`! Given `ex : EligiblePaid raw h x` and `rel : RelatedUpper raw p₀ h g`, `astra-w23`'s `EligiblePaid.moveAway` (`Uniform2752NonceAwayEligibility.lean:54`) forms the hybrid background `b q := if DirectGate.Direct q then g q else x.h q` and applies `firstPaid x.m (a := x.a) top (selectPhys_some x.selected).1` to construct a **new first-trial (`y.i = 0`, empty prior scan list!) witness `y : Paid`** satisfying `y.p = x.p`, `EligiblePaid raw g y` (matching `g` on **all** `DirectGate.Direct` queries, including at `p₀`!), and `(Payment.result x .ht0).2.2 = (Payment.result y .ht0).2.2`!
   - **Correction to Earlier `G4` Test (`ReaderSearchPublicAudit2752.md`)**: Our earlier `77500d574c` draft of Suite `G4` omitted `ModelPaidRun(1, 5, hz, False)` from `universe_runs` even when `scan_depends_on_p0_direct = False`. Once `dep = False` first-trial runs (`firstPaid`) are included in `universe_runs`, at `raw = 5`, `hy = (1,2,0,1,2,0,0)`, `hz = (1,2,0,2,2,0,0)`, the fixed witness `ModelPaidRun(1, 5, hy, False)` fails direct agreement at `hz`, **while `ModelPaidRun(1, 5, hz, False)` passes `eligible_paid_v_direct(5, hz, _)` with the exact same top leaves `(5 · 31 + 1) mod 97 = 59` and `.ht0` carry `(59 · 13 + 2 · 7 + 0 · 3 + 1) mod 64 = 14`**! Moreover, `PublicEligible` (replacing `DirectGate.Direct` by `SearchPublic`) has the exact same attainable `(p, carry)` pairs as `EligiblePaid` (`NoncePublicClosure2752.md`), while keeping `DirectGate.Direct` in `EligiblePaid` leaves all callers untouched.

---

### 4. Cost & Savings Ranges

- **Pre-VM `MemberTab` / `MarkedPair` audit & fixes**: `0` new modules (`measured`), `0 B` RISC-V binary delta (`measured`), prevented `1–2` failed Linux VM build round-trips (`900–2,400 s` VM wall time `estimated`).
- **`H`-completion `R.14.1` congruence stack (`EligiblePaid` / `offerCarry` / `offerInputs` → `orderedTable` / `orderedCache` / `quarterExam`)**: `+0` to `+6` small modules (`measured`: `6` focused modules `526` LoC on `d288a6bc05`, or `+55..+90` LoC inline `estimated`), `0 B` RISC-V binary delta (`measured`), **`0` changes to `EligiblePaid` required** (`measured`).

---

## Stage 2 — Corrected Worked Proofs (`EligiblePaid.moveAway` Witness Transport, `H`-Completion Overlay Congruences, and `orderedCache` Projection) + Executable Falsification

### 5. Worked Proofs for `R.13.7` (`DirectAgreement`) and `R.14.1` (`overlay` Carry & `higher` Invariance)

#### 5.1 `R.13.7` Existential Witness Transport (`EligiblePaid.moveAway` & `PublicEligible` Equivalence)

Let `RelatedUpper (raw : RawTable) (p₀ : P) (h g : Hash) : Prop` record:
1. `∀ q ∈ queryList (TopReplay.mixed raw h) (allTrees 0), ∀ i, cls q = some i → g q = h q` (yielding equal `mixed` lists via `UpperWalk.onList`, equal `layerLeaves 0 3 0` via `TopReplay.evalList` + `TopReplay.firstTree`, and `Scheduled raw h y.h → Scheduled raw g y.h`), and
2. `∀ q, DirectGate.Direct q → Away p₀ q → g q = h q`.

**Theorem 5.1 (`EligiblePaid.moveAway`, `src/Uniform2752NonceAwayEligibility.lean:54`)**.
*If `ex : EligiblePaid raw h x` and `rel : RelatedUpper raw p₀ h g`, then there exists `y : Paid` with `y.p = x.p`, `EligiblePaid raw g y`, and `(Payment.result x .ht0).2.2 = (Payment.result y .ht0).2.2`.*

*Proof sketch (`astra-w23` / `ReaderSearchPublicAudit2752.md`).*
1. Set `b : Hash := fun q => if DirectGate.Direct q then g q else x.h q`. On every `SignerLog.Scan.TargetStages.common` query `q`, `row2752 q = none` (`Away p₀ q`), so if `Direct q` then `b q = g q = h q = x.h q` by `rel.2` and `dx`; otherwise `b q = x.h q`. By `root_common x.sk`, `evalWithAnswerFn b (Top.root Top.scanFull x.sk) = some x.roots`.
2. Apply `firstPaid x.m (a := x.a) top (selectPhys_some x.selected).1` to obtain a trial-`0` witness `y : Paid` with `y.sk = x.sk`, `y.h = firstHash x.sk x.m b x.a`, `y.p = x.p`, and `TopBank y.old`. Because `y` is a first trial (`y.i = 0`), there is **no** earlier scan prefix `i' < y.i` to preserve!
3. Because `firstHash_off` preserves every query with word-`0` ≠ `3`:
   - `y.h` agrees with `x.h` on all `common` queries (giving `Top.leaves y.sk` and `Top.fullPass` agreement),
   - `CoeffAt y.sk raw y.h` holds (tag byte `1 ∉ {0, 3, 4}`, so `¬ Direct q` and `y.h q = b q = x.h q`),
   - `Scheduled raw h y.h` holds (`cls q = some k` implies `¬ Direct q` and tag byte `0 ≠ 3`, so `y.h q = b q = x.h q = h q`, transported to `Scheduled raw g y.h` by `rel.scheduled`),
   - **`∀ q, DirectGate.Direct q → y.h q = g q`** holds across **all** `Direct` queries (including owner-`p₀` packets, since `byteAway dir.2.1` gives low byte `∈ {0, 4}`, hence `≠ 3`, and `if_pos dir` returns `g q`!),
   - On `SearchPublic q` (`Direct q ∧ ∀ z, Away z q`), `y.h q = g q = h q = x.h q` (`ok.2 p₀ : Away p₀ q`).
4. `LogCap.BootProof.physicalLaunchGoal y bank` + `ex.publicRing` produce `Launch y d e`, `RingCut y d e u`, and `(Payment.result x .ht0).2.2 = (Payment.result y .ht0).2.2`. Reversing `rel` gives `(offerInputs input f).higher s r ↔ (offerInputs input f).higher t r`, and `offerCarry_eq` + `Fin.ext` give `offerCarry s r = offerCarry t r` (closing `offerStartAcross`, `offerAgreement`, and `winnerAgreement` via `orderedAfterCatalog = rfl`). $\square$

*(Remark — `PublicEligible` equivalence, `NoncePublicClosure2752.md`: Defining `PublicEligible raw h x` with `SearchPublic` in place of `DirectGate.Direct`, the exact same construction with `b q := if DirectGate.Direct q then h q else x.h q` proves `(∃ x, x.p = p ∧ PublicEligible raw h x ∧ (result x .ht0).2.2 = c) ↔ (∃ x, x.p = p ∧ EligiblePaid raw h x ∧ (result x .ht0).2.2 = c)`.)*

---

#### 5.2 `R.14.1` Fixed-Witness Overlay Invariance via the Auxiliary Completion `H` (`NonceOverlayCarry2752.md`)

**Qualification Q1 (`Keeps` fails on raw ordinary overlays at genuine salt cells)**:
Let `t : Member F T a D R`, `h := ordinaryHash t = extend D ∅ (MemberTab.tab t)`, `P := plan (compiled (directRows d hb) Q) sites`, `G := P.gate t i j`, and `A := P.mask i j D t` (`= fun q : D => q.val ∈ freeP G.fams G.Δ G.sk`). For `g := extend D ∅ (overlay A (MemberTab.tab t) z)`, **`Keeps G D g` does NOT hold in general**: at a genuine salt query `q ∈ D` (`Gen (key i j) q`), `Gen` excludes `q` from `freeP`, so `g q = h q` (e.g. `0`), whereas `G.T q` is the installed salt word (e.g. `1`).

**Theorem 5.2 (`overlay_scheduled_and_direct` & Fixed-Witness `EligiblePaid` / `offerCarry` Congruence)**.
*Suppose `g : Hash` satisfies off-mask agreement with `h := ordinaryHash t` on `D`:*
$$\text{off\_mask} : \forall q \in D,\quad q \notin \text{freeP } G.\text{fams}\ G.\Delta\ G.sk \implies g\ q = h\ q$$
*(in particular, `g := extend D ∅ (overlay A (MemberTab.tab t) z)` for any `z : Tables D`). Define the auxiliary completion:*
$$H : \text{Hash} := \text{fun } q \Rightarrow \text{if } q \in \text{freeP } G.\text{fams}\ G.\Delta\ G.sk \text{ then } g\ q \text{ else } G.T\ q.$$
*Then:*
1. `keepH : Keeps G D H` *holds pointwise, and **`∀ q ∈ D, H q = h q → g q = h q`**;*
2. `TopReplay.Scheduled t.val.2.1.1 h g ∧ ∀ q, DirectGate.Direct q → g q = h q`;
3. *For **every fixed `x : Paid`**, `EligiblePaid t.val.2.1.1 g x ↔ EligiblePaid t.val.2.1.1 h x`;*
4. *For every `p : P` and `u'` with `u'.val.2.1.1 = t.val.2.1.1` and `ordinaryHash u' = g`, `offerCarry u' p = offerCarry t p`, `(offerInputs input f).start u' p = (offerInputs input f).start t p`, and `(offerInputs input f).higher u' p = (offerInputs input f).higher t p`.*

*Proof.*
1. For `q ∈ D` with `q ∉ freeP G.fams G.Δ G.sk`, `H q = G.T q` by `if_neg`, which is `Keeps G D H`. Now suppose `q ∈ D` and `H q = h q`: if `q ∈ freeP G.fams G.Δ G.sk`, then `g q = H q = h q`; if `q ∉ freeP G.fams G.Δ G.sk`, then `g q = h q` directly by `off_mask q hqD hnot` (**never** evaluating `H q = g q` on genuine cells!).
2. Let `atRow : Attached (compiled (directRows d hb) Q t).menu _ h (key i j) G := attached (prepare (compiled (directRows d hb) Q)) sites t i j`.
   - For `q ∈ queryList (TopReplay.mixed t.val.2.1.1 h) (allTrees 0)` with `cls q = some k`: `q ∈ D` by `hb (UpperWalk.bank (UpperWalk.step ck))`, and `TopReplay.scheduled atRow keepH hb rfl` gives `H q = h q`, hence `g q = h q` by (1).
   - For `dir : DirectGate.Direct q`: `q ∈ D` by `hb (Bank.included dir.1)`, and `DirectGate.read atRow keepH hb (directFixed d hb Q t) dir` gives `H q = h q`, hence `g q = h q` by (1).
3. By (2), `TopReplay.mixed t.val.2.1.1 h` and `TopReplay.mixed t.val.2.1.1 g` agree on `queryList (TopReplay.mixed t.val.2.1.1 h) (allTrees 0)`, so `UpperWalk.onList` / `queryList_and_eval_eq` identifies the `allTrees 0` query lists and `layerLeaves 0 3 0` evaluations (`TopReplay.firstTree`). Thus `Top.leaves`, `TopReplay.Scheduled`, and `DirectGate.Direct` each agree for the **same** `x : Paid` (while `Launch`, `RingCut`, and `CoeffAt` do not mention `h` or `g`).
4. Immediate from (3), `EligiblePaid.carry`, `Fin.ext`, and `propext`. $\square$

---

### 6. Executable Falsification Summary (`tools/falsify_r54_goodat_upgrade.py`)

Command: `python3 -I -B tools/falsify_r54_goodat_upgrade.py` — **`5/5` suites PASS in `2.67 s` (`measured`)**:

| Suite | Target & Method | Scale (`measured`) | Runtime (`measured`) | Result |
| --- | --- | --- | --- | --- |
| **`G1`** | Live git/kernel hygiene audit of `d288a6bc05` (`79` new/modified `.lean` modules over `7a34c2691b`, `lakefile.toml`, `#print axioms`, `0` forbidden tokens) + verification that all earlier `B1`–`B3` `MemberTab` & `MarkedPair` issues are resolved and `orderedAfterCatalog = rfl` | `79` modules (`7,329` LoC) | `2.10 s` | **PASS** |
| **`G2`** | `Ordered.checkedNone` / `higher` caveat, `(offerInputs I f).withCarry I offerCarry = offerInputs I f` (`rfl`), `offerCarry_eq` choice-independence across distinct `Paid` witnesses, and `PaidInactiveSuccess` + `higher := False` ablation | `4,096` configurations | `0.04 s` | **PASS** (`higher := False` fails `4,096/4,096` via `checkedNone`) |
| **`G3`** | Paired `(physical, focused)` state-machine simulation across `TrackedSides` (`≤ 176` net), `TrackedTip` / `Append.runTracked` (`≤ 264 + 7*c_j` net, `pass = x7 = 0`), non-tip `PublicWalk` (`i ≠ j ≤ n`, `StableWords`), `TrackBudget.prepend` (`Back 1` `≤ 84845` vs `Back 0`), `trackOffer`, and `exitUnique` + bare-`good` negative ablation | `864` paired execution traces + ablation | `0.001 s` | **PASS** |
| **`G4`** | `R.14.1` overlay invariance + **corrected `W3` check**: fixed witness `ModelPaidRun(1, 5, hy, False)` fails at `hz`, moved `firstPaid` witness `ModelPaidRun(1, 5, hz, False)` passes with leaves `59` and carry `14`, and **both** unmodified `DirectGate.Direct` `EligiblePaid` and `PublicEligible` (`SearchPublic`) satisfy `DirectAgreement` & existential carry equivalence | `12,960` `R.14.1` checks + `729` `Away p₀` pairs + `810` carry runs | `0.46 s` | **PASS** |
| **`G5`** | Full `R.14.1` 5-level congruence stack (§7: `EligiblePaid` → `offerCarry` → `offerInputs` → `orderedTable` → `orderedCache` / `quarterExam` / `freeP` `P.mask`) under `overlay A tab z`, including **`2,880` `Trap W4` unexamined-rank vector mutations** + **`H`-completion genuine-salt counterexample check** | `15,552` overlay shifts + `H`-completion check | `0.07 s` | **PASS** |

---

### 7. Downstream `orderedTable`, `orderedCache`, and `quarterExam` Overlay Congruences via `H`-Completion (`NonceOverlayCache2752.md`)

Let `d` be any `DirectData`, `f` any `OwnerInputs` (specialized at the call site to `F₀ := offerInputs input f₀` via Theorem 5.2(4)), `o := orderedData d f`, `rs := directRows o hb`, `P := plan (compiled rs Q) sites`, `t, v : Member F T a D R`, `h := ordinaryHash t`, `g := ordinaryHash v`, `G := P.gate t i j`, and `H q := if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q` (satisfying `keepH : Keeps G D H` and `imp : ∀ q ∈ D, H q = h q → g q = h q` by Theorem 5.2(1)). Assume:
- `h_seed : (d.row v).seed = (d.row t).seed` (`=: S`),
- `h_start : f.start v = f.start t`, `h_high : f.higher v = f.higher t` *(supplied for `F₀ := offerInputs input f₀` by Theorem 5.2(4) whenever `v.val.2.1.1 = t.val.2.1.1`)*,
- `off_mask : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q`.

#### 7.1 `ordinaryZeros`, `orderedTable`, and Present-Rank Vector Stability (`NonceOverlayCache2752` / `Uniform2752NonceOverlayObservation`)

1. **`U S g = U S h` and `ordinaryZeros S g p = ordinaryZeros S h p`** *(no claim about `physicalZeros sk g p`!)*:
   - For every non-out, non-seed deep query `q = packet (U S h) l`, `q ∈ D` (`hb (Bank.included rfl)`), and `readDeep atRow keepH cover l ok ns` gives `H q = h q`, hence `g q = h q` by `imp`. By `ReaderInstalledDeep2752.labels_eq S h g`, `U S g = U S h`, so `ordinaryZeros S g p = ordinaryZeros S h p` (`=: z_p`, which also equals `physicalZeros (key i j) H p` via `actualZeros atRow keepH hb p`, **without** asserting anything about `physicalZeros (key i j) g p`).
   - Pointwise lift to `Ordered.focused p z_p`: for fixed zeros `z_p`, `(H q = h q → g q = h q)` on `q ∈ D` lifts immediately to `Ordered.focused p z_p H Q = Ordered.focused p z_p h Q → Ordered.focused p z_p g Q = Ordered.focused p z_p h Q` (at canonical quarters via the redirected `ringQuery` in `D`; at `publicAt`/`lowAt` via `Q ∈ D`; elsewhere both are `0`).
2. **`orderedTable d f v p = orderedTable d f t p` across ALL `p : P` + present-rank vector agreement**:
   - **Active `p` (`act : (orderedCache d f t).active p`, `orderedTable d f t p = some r`)**:
     * For every `(o_p, j_s, i_r)` with `r.present o_p j_s i_r`, `orderedExamined d f hb Q t p act yes` gives `ExaminedRank`, so `readMiddle` / `readExamined` on `H` followed by `imp` proves **`ordinaryVector d.row v p o_p j_s k i_r = ordinaryVector d.row t p o_p j_s k i_r` for all `k : Fin 8`**!
     * Applying `replayAllowed` to `yes` (with `DirectGate.read` + `imp` on public queries and `focusedRank` on `H` + the focused implication on rank dependencies, plus `h_start, h_high`) yields `orderedTable d f v p = some r = orderedTable d f t p`.
   - **Inactive `p` (`off : ¬ (orderedCache d f t).active p`)**:
     * `extraRecorded` supplies `RecordsLeaf (compiled rs Q t).menu p`, so `inactiveFocused atRow keepH hb off fixed recd` + the focused implication gives `Ordered.focused p z_p g = Ordered.focused p z_p h`, `focusedVector` gives **`ordinaryVector d.row v p = ordinaryVector d.row t p`** on all coordinates, and unfolding `Ordered.observed` with `h_start, h_high` yields `orderedTable d f v p = orderedTable d f t p`.

#### 7.2 Projecting Present-Rank Agreement to `orderedCache` & `quarterExam` (`Trap W4`) and Qualification Q2 on `fixedTable`

1. **`orderedCache` and `quarterExam` (`h_one : f.one v = f.one t`, `h_two : f.two v = f.two t`)**:
   - Even though `ordinaryVector d.row v p` and `ordinaryVector d.row t p` differ on unexamined active ranks (`¬ r.present o_p j_s i_r`, `2,880` cases in Suite `G5`), `Ordered.lookup` at `R p = some r` evaluates `ordinaryVector` only on `Ordered.live r` (`Ordered.observeEq (orderedCovered d f yes)`), and `Ordered.linkedPair` evaluates tips only at child sectors `7` where `Snapshot.presentBranch` guarantees `r.present`! Substituting equal `R`, `Ordered.lookup`, `Ordered.linkedPair`, `f.one`, and `f.two` gives:
     $$\text{orderedCache } d\ f\ v = \text{orderedCache } d\ f\ t, \qquad o.\text{quarterExam } v = o.\text{quarterExam } t.$$
2. **`winnerOrdered` Mask Equality vs `fixedTable` Salt Qualification (`Qualification Q2`, `NonceOverlayCache2752.md` & `NonceWinnerColumns2752.md`)**:
   - Because `winnerData.accepted` (`s.Wins D`) and `withReachedCatalogBy`'s `catalog` enter `Menu.ordinary` solely through `Deep.sign`, `NonceWinnerColumns2752` identifies the `winnerOrdered` sampling mask `P.mask` with the `orderedData` mask; combining `OverlayScan` (`TopReplay.normalized` & `keptScan`), `OverlayRoot` (`rootCells` & `packetKey`), `UpperWalk.undo`, and `orderedCache`/`quarterExam` equality above (plus `(d.row v).input = (d.row t).input` and `d.release v = d.release t`) yields **`P.mask i j D v = P.mask i j D t`**.
   - **Qualification Q2 for `P.fixedTable`**: Off `freeP`, `P.fixedTable i j D _` (`Ordinary.table` / `installed_salt`) writes the member's signing salt word at every genuine salt query `q ∈ D` (`Gen (key i j) q`, which lies outside `freeP`!). Therefore, proving `P.fixedTable i j D v q = P.fixedTable i j D t q` off `P.mask i j D t` **additionally requires full 256-bit signing-salt equality `(d.row v).signing.salt = (d.row t).signing.salt`** (`Message → BitVec 256`, not merely 92-bit `starts` equality!).

#### 7.3 Supplying Full 256-Bit `signing.salt` (and `seed`) Equality from `DecodedKernel.fiberEquiv` + `posteriorSalt` (`R.13.2.2` × `R.12` × `R.14.1`)

At the concrete `R.14.1` call site (`ConcretePopulationSpec.shifted_live` in `src/ReaderConcretePopulation2752.lean:155–166`), full 256-bit `signing.salt` equality holds **without** modifying `DecodedKernel` or `installedGate`:

1. **Full 256-bit salt is already in `X_ker` (`Carbon3PosteriorKernelR13.md` §3.2)**:
   $$X_{\text{ker}} := (\text{Loc} \to \text{BitVec } 256) \times (\text{Message} \to \text{BitVec } 256) \times \text{SecretKey} \times ({↥F_{\text{msg}}} \to \text{BitVec } 256) \times \text{Option FibTab},$$
   with projections `A_seed (e : Rows tg.T a D (Fin dk.N)) : Loc → BitVec 256 := (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1` and **`A_salt (e : Rows tg.T a D (Fin dk.N)) : Message → BitVec 256 := (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).2.1`**, while `obsHead_fresh e` sets `(obsHead_fresh e).1 := fun m => Alias29.Contest.SaltWire.start (A_salt e m) = starts (A_salt e)` **definitionally (`rfl`)**.
2. **Exact recovery of full 256-bit `A_salt` through `posteriorData` (`Uniform2752NoncePosteriorStart.lean:73`)**:
   Install `d_post := posteriorData d₀ (freshAtMember F tg.T a D Q (Fin dk.N) fresh' same') obsHead_fresh A_salt G_game` (setting `(d_post.row u).seed := A_seed (freshAtMember … u)` as well) and `W := winnerOrdered input d_post f hb Q`. Because `head : (obsHead_fresh r).1 = starts (A_salt r)` is `rfl`, `posteriorSalt` (`writeNat` identity `(a / 2^92) * 2^92 + a % 2^92 = a`) yields for every member `u`:
   $$(d_{\text{post}}.\text{row } u).\text{signing.salt} = (\text{directRows } W\ hb\ u).\text{signing.salt} = A_{\text{salt}}(\text{freshAtMember } \dots\ u).$$
3. **Invariance across `dk.fiberEquiv` in `shifted_live`**:
   Given `v_fresh = ⟨liftedMove2752 … t, hlive t⟩` (`r := v_fresh.val.2.1.1`, `h := v_fresh.val.2.2.1 = MemberTab.tab t`, `s := v_fresh.val.2.2.2.2.2`), `shifted_live` sets:
   $$s' := \big(dk.\text{fiberEquiv } r\ h\ (\text{overlay } A\ h\ z)\ (dk.\text{dec } r\ h\ s)\ (\text{ker\_same } \dots)\ \langle s, \text{rfl}\rangle\big).1,$$
   and `e' := replaceTableSlot tg.T a D Q dk v_fresh.val (overlay A h z) s'`. For the corresponding member `v` with `liftedPerm2752 … v.val = e'`, `freshAtMember … t = (stripPrefix … v_fresh.val).1` and `freshAtMember … v = (stripPrefix … e').1`. By the subtype property **`(dk.fiberEquiv … ⟨s, rfl⟩).2`**:
   $$dk.\text{dec}\ r\ (\text{overlay } A\ h\ z)\ s' = dk.\text{dec}\ r\ h\ s!$$
   Projecting `.1` and `.2.1` gives **both** `(d_post.row v).seed = (d_post.row t).seed` **and full 256-bit signing-salt equality** `(d_post.row v).signing.salt = A_salt (freshAtMember … v) = A_salt (freshAtMember … t) = (d_post.row t).signing.salt`, closing `P.fixedTable i j D v q = P.fixedTable i j D t q` at every genuine salt cell `q ∈ D \ A`!

