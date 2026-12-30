# Free-Field Hunt Across the Selected 2,752 Security Route (`fc7853e0bb`)

**Author:** an independent reader
**Relay Task:** `20261229T095757Z-0238304f44` (Task 1)
**Public `main` Checkpoint:** `fc7853e0bb` (superseding `dfa585ec23` / `6589d4c931` in `docs/reduction/LeanRemaining2752.md`)

---

## Executive Summary of Highest-Value Free / Collapsing Finds

1. **Row `C` Direct-Completeness Bypass (Eliminates `S3–S7`, `K5–K7`, and `A1` from `images2752.Security`):**
   - `LeanRemaining2752.md` targets `Alias29.U2752.images2752.Security` (not `Certificate`), and `ReaderTop` (`R8`) only consumes `C : images2752.Completeness`.
   - In `honest_of_limits` (`src/Assembly2752Limits.lean:43-64`), on the `FailureEvidence.direct` route, `.1` (`Completeness`) is proved solely by:
     - `Keygen.total_and_terminates k.path k.fits` (`K1–K4` only; **`K5–K7` unused**),
     - `Verifier.LayerBudget.limits_proved Keygen.Image2752.image Signer.image` (already proved on `main`),
     - `Issued.verify_sign m.wire m.query m.accepts m.issue m.verify cycles room` (`S1, S2, S8–S12` only; **`S3–S7` / `SignLoop.Checked` unused**),
     - `images2752.completeness_of_lost_key_run a.lost a.eK eT key agree a.key tail budget` (`A2–A5` direct only; **`A1` / `AverageSign` / `PaidSign.Evidence` unused** — note `{model}` in `JointSeamAvg.failures_of_family`, `src/Uniform2752JointSeamAvg.lean:79`, is also an unused implicit parameter!).
   - Calling `completeness_of_lost_key_run` directly in `SecurityClose2752.lean` drops `SignLoop.Checked` (`S3–S7`), `KeyEvidence` moment/table (`K5–K7`), and `PaidSign.Evidence` (`A1`) from `images2752.Security`.

2. **In-Place Free Witnesses Inside `SignEvidence images2752 Salt Body` (`S1–S12`, `src/Assembly2752Limits.lean:20-34`) — Valid Even for Full `Certificate`:**
   Because `{Salt Body : Type}` are caller-chosen type parameters and both `SignLoop.Checked` and `Issued.Signing` existentially quantify `ready`:
   - **`S1` (`fuel := 1`), `S2` (`slots := 1`), `S3` (`slots_fit := by decide`), `S4` loop prices (`prices := ⟨⟨B, 0, 0, 0⟩, ⟨O, 0, 0, 0⟩⟩`), `S5` (`registers := ⟨.x0, .x0, .x0⟩`):** **ALL FREE.**
     - In `S6` (`SignLoop.Checked`, `src/SignLoopTermination.lean:129-134`), witness `ready := fun _ => False`. Then `SignLoop.Local` (`lines 85-94`) is vacuous (`⟨fun _ h => h.elim, fun _ h => h.elim⟩`) for dummy `registers` and `0` loop prices, reducing `S6 + S7` to one whole-run `Segment (images2752.image .sign) (fun _ => False) (initialState images2752 .sign i) B O` with `O + 130 * B < 2^36` (no register or memory counter loop invariant needed!).
     - In `S11` (`Issued.Signing ... 1 1`, `src/IssuedSignatures.lean:79-83`), witness:
       ```lean
       ready n k u := n = 1 ∧ k = 1 ∧ ∃ t,
         Issued.QueryAt (images2752.image .sign) (query m t) u ∧
         Issued.Path h (images2752.image .sign) True
           (Issued.Issue images2752 wire (accepts h m pk) t (h (query m t)))
           (writeHash u (h (query m t)))
       ```
       Then `Issued.Loop.exit` (`n = 0 ∨ k = 0` vs `n = 1 ∧ k = 1`) is vacuous and `Issued.Loop.step` (`n = 0, k = 0`) is 1 line — no two-counter `Issued.Loop` invariant over `2^25` scans / `26` slots is needed!
   - **`S8` (`wire : Issued.Wire 2752 Salt Body`):** **FREE.**
     Choose `Salt := Bytes 2752`, `Body := Bytes 2752`, and:
     ```lean
     def freeWire : Issued.Wire 2752 (Bytes 2752) (Bytes 2752) where
       stamp := fun t _ => t
       salt := id
       pack := id
       parse := some
       stamped := fun _ _ => rfl
       recover := fun _ => rfl
     ```
     Eliminates `Issued.SplitSalt.wire` and `SplitSalt.Layout` completely.
   - **`S10` (`accepts`) + `S12` (`verify`):** **COLLAPSE SO `S12` IS FREE (1 LINE).**
     For any chosen `query : Message → Bytes 2752 → Query` (`S9`, extracting the salt slice from `buf` to form the message query), define `S10`:
     ```lean
     def accepts (h : Hash) (m : Message) (pk : PublicKey) (buf : Bytes 2752) (_ : BitVec 256) : Prop :=
       Issued.Path h (images2752.image .verify) False (fun x =>
         Issued.QueryAt (images2752.image .verify) (query m buf) x ∧
         Issued.Path h (images2752.image .verify) False (Issued.Halt (images2752.image .verify))
           (writeHash x (h (query m buf)))) (initialState images2752 .verify (m, pk, buf))
     ```
     Then `S12` (`verify : ∀ h m pk, Issued.Verify images2752 freeWire h m pk (query m) (accepts h m pk)`, `src/IssuedSignatures.lean:101-107`) is literally:
     `intro h m pk buf b hp hv; cases Option.some.inj hp; exact hv`.
     And in `S11` (`issue`), because `h : Hash` is fixed upfront, any succeeding signer run halting with output `buf` already determines `t := buf : Bytes 2752` at its winning message-hash `ECALL`, and verifier acceptance only ever needs to be proved on `buf` actually emitted by `.sign` (never on arbitrary parsed buffers).

---

## Field-by-Field Audit Across All Five Structures

### 1. `Reader2752 a Q` (`src/Uniform2752SecurityImages2752.lean:77-100`, Rows `R1–R11`)

| Field(s) | Row | Status | Witness or Why Not Free |
|---|---|---|---|
| `Dm`, `hDm` | `R1` | **Free if no extra multi-block queries needed** | `Dm := runDomain2752 a`, `hDm := Finset.Subset.refl _`. Since `Bank.book ⊆ runDomain2752 a` (`src/Uniform2752RunDomain.lean:39`), all $2^{256}$ one-block queries (hence all draw cells of every `layoutDeep` block) are already in `runDomain2752 a`. Only enlarge `Dm` if `R4`/`R7` reference multi-block queries outside `InstallGame.domain`. |
| `rows : RowsPremise Dm Ut Us Ub Uo` | `R5` | **FREE (for ANY `Dm, Ut..Uo`)** | Confirmed reader-rows witness (`r.rows` is unread by `security_images2752` line 125): `B₀ := RawTable × Experiment.Seed Dm`, `B := B₀`, `record := id`, `keep := id`, `bt z t := (Ut z.1 z.2.1).W t z.2.2` (likewise `bs, bb, bo`, `rec_* := Iff.rfl`), `joint := (fun z => (z, z)) <$> avgKeys nu (Experiment.original Dm)`. |
| `sp : DrawSplit J` inside `ft, fs, fb, fo` | `R2` | **Generic ~10-line witness** | Given the injection `draw : Fin (2^256) ↪ J` (from `Bank.book ⊆ Dm`), set `N := {j : J // j ∉ Set.range draw}` and `cells : J ≃ N ⊕ Fin (2^256)` via `Equiv.Set.sumCompl` + `Equiv.Set.range` — no explicit non-draw packet list enumeration needed. |
| `Msg, fMsg, dMsg` | `R6` | **FREE** | `Msg := ShrincsGolf.Message` (`BitVec 256`), `fMsg := inferInstance`, `dMsg := inferInstance`. |
| `Ut, Us, Ub, Uo` + `ft, fs, fb, fo` (`short, pairs, carry, loss, issue`) + `C, coin, v, adv, amount, cmp, top` | `R1–R3, R6, R11` | **NOT jointly free** | In isolation without `top`, `Ut..Uo` + `ft..fo` are trivial (`enabled := False`, `zeros := ∅`, `exitOne := True`, `short := False`, `loss : 0 ≤ _`, `issue` vacuous) and `cmp` is trivial (`amount := 0`). Jointly with `top`, `security_2752_targets` (`src/Uniform2752ColumnsTargets.lean:178-198`) proves `ofReal biasFactor * 𝔼[amount] ≤ ofReal (Q / 2^127)` from `(ft..fo, cmp, hT, hM1, hH1)`. Thus `top` (`win a Q ≤ ofReal biasFactor * 𝔼[amount]`) requires proving the genuine security reduction; dummy `W = False` leaves bad keys in `strong (fail k)` where `mainCost ≪ 1` cannot bound real forgery/retry wins. |

### 2. `SignEvidence images2752 Salt Body` (`src/Assembly2752Limits.lean:20-34`, `S1–S12`)

| Field | ID | Status | Witness or Why Not Free |
|---|---|---|---|
| `fuel` | `S1` | **FREE** | `1` (using 1-step `ready` in `Issued.Signing`). |
| `slots` | `S2` | **FREE** | `1`. |
| `slots_fit` | `S3` | **FREE** | `by decide` (`1 < 2^64`). *(Also unused if `C` calls `completeness_of_lost_key_run` directly.)* |
| `prices` | `S4` | **Loop fields FREE** | `⟨⟨B, 0, 0, 0⟩, ⟨O, 0, 0, 0⟩⟩` (`scan = attempt = finish = 0`); only whole-run `B, O` needed. *(Entirely unused on direct `C`.)* |
| `registers` | `S5` | **FREE** | `⟨.x0, .x0, .x0⟩` (unused when `SignLoop.Checked` picks `ready := fun _ => False`). *(Unused on direct `C`.)* |
| `sign_path` | `S6` | **Reduced (or unused on direct `C`)** | With `ready := fun _ => False`, `SignLoop.Local` is free (`h.elim`), leaving only whole-run `Segment (images2752.image .sign) (fun _ => False) (initialState ...) B O`. *(Unused for `images2752.Security` on direct `C`.)* |
| `sign_room` | `S7` | **`decide` once `B, O` fixed (or unused on direct `C`)** | `O + 130 * B < 2^36`. *(Unused for `images2752.Security` on direct `C`.)* |
| `wire` | `S8` | **FREE** | `Salt := Bytes 2752`, `Body := Bytes 2752`, `⟨fun t _ => t, id, id, some, fun _ _ => rfl, fun _ => rfl⟩`. |
| `query` | `S9` | **1-line data def** | Extract salt bytes from `buf : Bytes 2752` and form the message query `(salt, m)` hashed by both `.sign` and `.verify`. |
| `accepts` | `S10` | **FREE (definitional collapse with `S12`)** | Set `accepts h m pk buf _` to the exact `Issued.Path h (images2752.image .verify) False ...` body of `Issued.Verify`. |
| `issue` | `S11` | **NOT free (reduced)** | Genuine sign+verify correctness on `images2752` (for fixed `h, sk, m, pk`: either `.sign` fails, or it queries `query m buf`, halts outputting `buf`, and `.verify` accepts `buf`). |
| `verify` | `S12` | **FREE (given `S8 + S10`)** | `intro h m pk buf b hp hv; cases Option.some.inj hp; exact hv`. |

### 3. `KeyEvidence images2752 A` (`src/Assembly2752.lean:21-28`, `K1–K7`)

| Field | ID | Status | Witness or Why Not Free |
|---|---|---|---|
| `plan` | `K1` | **Supplied on `main`** | `A := Keygen.RootPackets.Pair`, `KeygenTie.plan` (`src/Top2752KeygenTie.lean:95-96`). |
| `budget` | `K2` | **Determined by `K4`** | `KeygenTie.budgetOf T` (`⟨12, BL+BP+BR, XL+XP+XR+XK, 104⟩`) once uniform `Tie` bounds are fixed. |
| `fits` | `K3` | **`decide` once `K2` fixed** | `budget.bound < 2^36`. |
| `path` | `K4` | **NOT free** | Supplies `∃ pk, keygen = some pk` and `cycles < 2^36` (`Keygen.total_and_terminates`) on `Keygen.Image2752.image`. |
| `table` | `K5` | **FREE** | `fun sk => footprint (liftM (plan.tree sk) : OracleComp World _)`. *(Unused on direct `C`.)* |
| `covers` | `K6` | **FREE** | `fun _ => Finset.Subset.refl _`. *(Unused on direct `C`.)* |
| `cost` | `K7` | **FREE (1 line on `main` given `K1, K3, K4`)** | `fun sk => ((path sk).budget_iff fits (table sk) (covers sk)).mp (Keygen.keygen_budget_map (path sk) fits KeygenTie.narrow (KeygenTie.model sk))` (`src/KeygenTreeMoment.lean:113`, `src/Top2752KeygenTie.lean:67-79`). *(Also unused on direct `C`.)* |

### 4. `AverageEvidence images2752` (`src/Assembly2752.lean:67-72`, `A1–A5`)

| Field | ID | Status | Witness or Why Not Free |
|---|---|---|---|
| `model` (`AverageSign`) | `A1` | **4/5 sub-fields FREE; `moment` NOT free (and `A1` ENTIRELY UNUSED on direct `C`)** | In `AverageSign` (`src/SignAverageMoment.lean:41-46`): `queries := Finset.univ.biUnion (fun m => footprint (liftM (images2752.run .sign (sk, m)))) ∪ footprint (liftM (lost sk))`, `covers := ...` (free), `count (m,g) := (evalWithAnswerFn (extend queries ∅ g) (images2752.run .sign (sk, m))).compressions` (free), `dominates := fun _ _ => le_rfl` (free). Only `moment` requires proof — and `model` is completely unused for `Completeness` on direct `C`! |
| `lost`, `eK` | `A2, A3` | **Supplied defs** | `lost := KeygenTie.plan.lost`, `eK := 717 / 2^142`. (`lost := fun _ => pure false`, `eK := 0` fails `tail` because top-tree miss probability $\approx 2^{-134} \gg 2^{-384}$.) |
| `key` | `A4` | **NOT free** | Needs `Plan.lost_bound` inputs (`x`, `onMiss` for `Top.root scanFull sk`). |
| `failures` | `A5` | **`small`/`covers` or `budget` FREE; `tail`/`early` NOT free** | On `split`: `small := key_split` (on `main`), `covers` FREE with `queries` above; `early` open. On `direct`: `budget` proved (`key_direct` + `frames_only_budget`); `tail` (`≤ 2^-395`) open. |

### 5. `Narrow.security_images2752_rankStep` Inputs (`src/Uniform2752FinalPProductRootCostV5N.lean:110-118`)

| Input | Status | Witness or Why Not Free |
|---|---|---|
| `[Fact (RankStepHoldsNarrow sharedEBank)]` | **Proved on `main`** | `Uniform2752FinalPProductRankSlicesAll.rankStepHoldsNarrow_fact` (`line 92`). |
| `hM1` | **Closed `ℚ` bound (NOT free); `Sheet` dummy fields FREE** | `10^6 * (5713/4002) * tableCost repairRate ≤ 10375`: no free parameters. Inside `hM1_of_fold`, `S := ⟨5713/4002, 0, 0, 0, 0⟩` (`pad, budget, linCap, heavyCap = 0`) and `hS := rfl` are free; `retain, joint, late` are genuine numeric bounds. |
| `hH1` | **Closed `ℚ` bound (NOT free); 11/15 `hH1_of_inputs` args FREE (`H0`)** | `10^6 * largeBill coreHeavy ≤ 71358/100`: no free parameters. In `HeavyBillParts.hH1_of_inputs` (`src/Uniform2752HeavyBillParts.lean:80`), `Rp := fun k q => prob q (Event.regular k)`, `hR := fun _ _ _ _ => le_rfl`, `A := fun _ _ _ _ => True`, `B₁..B₄ := ∅`, `h₁..h₄` (`card_empty`), and `cover` (vacuous) are all free (`H0`), leaving `h16, h32, h64, rest, hm, hf` (and `rest ≤ 388,974,387 + ... ≤ 390,189,042` still holds with `A = True`). |
| `hkg` | **NOT free (reduced to 1-block queries)** | `∀ h sk, 380724 ≤ calls h (machinePrograms images2752 .keygen sk)`. Since `keygen_compressions` (`380724 ≤ compressions`) is already unconditional (`src/Uniform2752KeygenFloor.lean:51`), `hkg_of_extra` (`line 67`) / `hkg_of_key_extra` (`line 146`) reduces `hkg` to `extraBlocks = 0` (all keygen queries are 1 block). |
