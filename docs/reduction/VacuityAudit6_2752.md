# Vacuity audit: top-level `images2752.Security` entry points and remaining R/M/H hypotheses

Audit against `main` at `d50fcdda7d96525b9075f807df5325facc6b805c` and the
proposed Bands security closure on a worker branch at
`43558bf2bf6cd8dc4d7a88a1ebf026047736d840` (`src/LowBalance2752.lean`,
`src/SecurityBands2752.lean`, and `docs/reduction/LowBalance2752.md`).

Each top-level security entry point and low-bill bridge is checked for:

1. **Already-discharged inputs (`rank` and `hkg`) and target conclusion**
   (confirming zero hidden premises or non-standard axioms, exact match with
   `Narrow.security_images2752_rankStep`, and exact match of the conclusion
   `Alias29.U2752.images2752.Security` with `ShrincsGolf.Certificate.security`);
2. **Exact binder-to-supplier type matching** for every remaining named
   hypothesis (`R`, `low`/`hM1`, `retain`, `joint`, `late`, `high`/`hH1`, plus
   `hkg` on `SecurityClose2752.images2752_security`);
3. **Satisfiability / non-vacuity of every hypothesis** (especially closed
   propositional inequalities over fixed definitions on `main`, where any
   false inequality or unit-scale mismatch would make the premise equivalent to
   `False` and render `images2752.Security` vacuous).

---

## Summary verdict

| # | Declaration | File and commit | Remaining named hypotheses | Verdict |
|---|---|---|---|---|
| 1a | `Alias29.U2752.images2752_security_of_bills` | `src/SecurityBands2752.lean` (a worker branch, `43558bf2bf6cd8dc4d7a88a1ebf026047736d840`) | `R`, `low`, `high` (`rank` + `hkg` discharged) | **PASS** |
| 1b | `Alias29.U2752.images2752_security_of_bands` | `src/SecurityBands2752.lean` (a worker branch, `43558bf2bf6cd8dc4d7a88a1ebf026047736d840`) | `R`, `retain`, `joint`, `late`, `high` (`rank` + `hkg` discharged) | **PASS** |
| 1c | `Alias29.U2752.images2752_low_bill_of_bands` | `src/LowBalance2752.lean` (a worker branch, `43558bf2bf6cd8dc4d7a88a1ebf026047736d840`) | `retain` (`F = 1136`), `joint` (`2530580843` ticks), `late` (`1144`) | **PASS** |
| 2a | `Alias29.U2752.images2752_security` | `src/SecurityClose2752.lean` (`main`, `d50fcdda7d96525b9075f807df5325facc6b805c`) | `R`, `hM1`, `hH1`, `hkg` (`rank` discharged; `hkg` already proved on `main`) | **PASS** |
| 2b | `Alias29.U2752.images2752_low_bill` | `src/SecurityClose2752.lean` (`main`, `d50fcdda7d96525b9075f807df5325facc6b805c`) | `{F J L}`, `retain`, `joint`, `late`, `hF ≤ 1432`, `hJ ≤ 4271/2`, `hL ≤ 1144` | **PASS** (instantiate at `F = 1136`, not `1023.28`) |
| 2c | `Alias29.U2752.images2752_low_bill_of_ticks` | `src/SecurityClose2752.lean` (`main`, `d50fcdda7d96525b9075f807df5325facc6b805c`) | `retain` (`F = 102328/100`), `joint` (`2224520771` ticks), `late` (`1144`) | **FLAG (stale `F = 1023.28` cap)** — no `retain_natural` route can discharge `retain ≤ 1023.28 + 0.123`; use `images2752_low_bill (F := 1136)` or `images2752_low_bill_of_bands` instead (see §2.2a) |

*Integration note for landing `43558bf2bf6cd8dc4d7a88a1ebf026047736d840` on `main`:*
`src/LowBalance2752.lean` and `src/SecurityBands2752.lean` contain zero banned
tokens (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `#eval`, etc.)
and include `#print axioms` checks, but neither module prefix is covered by the
existing `lakefile.toml` globs (`Uniform2752*`, `SecurityClose2752`, etc.), so
landing them on `main` requires adding `LowBalance2752` and `SecurityBands2752`
to `lakefile.toml`.

---

## 1. Verification of the target conclusion and already-discharged inputs (`rank` and `hkg`)

### 1.1 Target conclusion (`Alias29.U2752.images2752.Security`)

All three top-level security theorems (`images2752_security_of_bills`,
`images2752_security_of_bands`, and `images2752_security`) conclude
`Alias29.U2752.images2752.Security`, which unfolds (`src/ShrincsGolf/Statements.lean:54`,
`src/Images2752.lean:12`) to:

```lean
∀ (adversary : ShrincsGolf.Adversary images2752.sizes) (Q : Nat), 1 ≤ Q →
  Pr[fun (won, calls) => won = true ∧ calls ≤ Q |
    images2752.securityExperiment adversary] ≤ (Q : ENNReal) / 2 ^ 128
```

* **Exact `Certificate` fit:** This is definitionally equal (`rfl`) to the
  `security : submission.Security` field of
  `ShrincsGolf.Certificate images2752 C` (`src/ShrincsGolf/Statements.lean:77`),
  for the concrete 2,752-byte RV64 submission
  `images2752 = submission Keygen.Image2752.image Signer.image Verifier.image`.
* **No leftover `Completeness` premise on the top theorem:** Honest-failure
  deletion (`Completeness`, or direct lost-key/joint-tail deletion via
  `installedWin_permuted`) is absorbed inside the reader constructor supplying
  `R`, meeting the milestone requirement of [LeanRemaining2752](LeanRemaining2752.md)
  that the final `images2752.Security` declaration carry no unproved hypotheses.
* **Non-triviality:** `images2752.Security` bounds every computationally
  unbounded query adversary (`1 ≤ Q`) by `Q / 2^128` (`0 < Q / 2^128`), a
  proposition that is `False` for a forging-vulnerable verifier image.

### 1.2 Discharged input 1: `[Fact (RankStepHoldsNarrow sharedEBank)]`

* **Consumer:** `Short2755.Primary.RootGame.Alias29.External.Strong2754P.Narrow.security_images2752_rankStep`
  (`src/Uniform2752FinalPProductRootCostV5N.lean:109`) takes the typeclass
  instance
  `[Fact (Uniform2754.ChainDetailed.Product.RankStepHoldsNarrow Uniform2754.ChainDetailed.Product.SharedEBank.sharedEBank)]`.
* **Supplier (on `main`):** `Uniform2754.ChainDetailed.Product.rankStepHoldsNarrow_fact`
  (`src/Uniform2752FinalPProductRankSlicesAll.lean:94`), imported by both
  `src/SecurityClose2752.lean:3` and `src/SecurityBands2752.lean:2`.
* **Audit:** `rankStepHoldsNarrow_fact` is a **closed** `instance` with zero
  hypotheses, proved from `rankStepHoldsNarrow_of_slices RankCert.fullSlicesHold`
  over the 21 kernel-checked slice certificates `RankCert.sliceK_<sh>_<m>`.
  Typeclass synthesis resolves the `[Fact …]` binder of
  `Narrow.security_images2752_rankStep` identically in both modules.

### 1.3 Discharged input 2: `hkg` (deliverable **G**)

* **Consumer:** `Narrow.security_images2752_rankStep` (and
  `SecurityClose2752.images2752_security`, where `hkg` is still listed as an
  explicit 4th hypothesis) takes:
  ```lean
  (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
    (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .keygen sk))
  ```
* **Supplier (on `main`):** `Alias29.U2752.KeygenFloor.hkg`
  (`src/Uniform2752KeygenPrefix.lean:596`, byte-for-byte identical on `main` and
  on `43558bf2bf6cd8dc4d7a88a1ebf026047736d840`), imported by
  `src/SecurityBands2752.lean:3`:
  ```lean
  theorem hkg : ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk) :=
    hkg_of_prefix keygen_prefix
  ```
* **Audit:** `KeygenFloor.hkg` is a **closed** theorem (`0` hypotheses, `0`
  banned tokens) proving via `CSeg` and `PrefixCalls` that for every `h : Hash`
  and `sk : SecretKey`, the loader (`12` steps, `0` calls), the HT3 leaf tree
  (`29,215,287` steps, `380,723` one-block HASH calls: `447` PRF coefficient
  calls + `412 × 923` chain/leaf calls), and the first parent tip (`1` call)
  execute within `CYCLE_LIMIT = 2^36`. Its conclusion matches the `hkg` binder
  of `Narrow.security_images2752_rankStep` and
  `SecurityClose2752.images2752_security` definitionally (`rfl`), and
  `SecurityBands2752.images2752_security_of_bills` passes `KeygenFloor.hkg`
  directly as the 4th argument of `Narrow.security_images2752_rankStep`.

---

## 2. Detailed audit of each remaining named hypothesis (R / M / H)

With `rankStepHoldsNarrow_fact` and `KeygenFloor.hkg` supplied,
`images2752_security_of_bills` leaves **3** named hypotheses (`R`, `low`,
`high`) and `images2752_security_of_bands` expands `low` into **3** component
inequalities (`retain`, `joint`, `late`), leaving **5** named hypotheses
(`R`, `retain`, `joint`, `late`, `high`).

Crucially, except for `R` (which quantifies over `(a, Q)`), **`low`, `retain`,
`joint`, `late`, and `high` are closed rational inequalities** over fixed
definitions on `main` (`retainedAt`, `exactRows`, `lateSum`, `repairRate`,
`coreHeavy`). If any one of those closed inequalities were false (for example,
off by a `10^6` or `2^20` scale factor, or capped below the true value of its
left-hand side), that hypothesis would be equivalent to `False` and would make
the security theorem vacuous. Below, every hypothesis is checked for both
**exact supplier type match** and **mathematical truth / positive slack**.

### Overview table of remaining hypotheses

| Hypothesis | Entry point(s) | Exact Lean binder type (in `namespace Alias29.U2752`) | Intended discharging declaration | Conclusion matches binder? | Satisfiable (non-vacuous)? |
|---|---|---|---|---|---|
| `R` | `images2752_security_of_bills`, `images2752_security_of_bands`, `images2752_security` | `∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q` | `ReaderCharge.preparedReader` (`src/Uniform2752ReaderAssembly.lean:38`, a worker branch, `a226a2d37242e122c609a41b8221a7d3e81d5ca9`) wrapped in `reader2752` (deliverable **R**) | **Exact return-type match (`rfl`)** once `preparedReader`'s remaining R1–R4, R6–R10, C, F inputs are supplied per `(a, Q)` | **YES** (true for all `a` and all `380724 ≤ Q ≤ 2^127 + 2`) |
| `low` / `hM1` | `images2752_security_of_bills` (`low`), `images2752_security` (`hM1`) | `10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375` | `Alias29.U2752.images2752_low_bill_of_bands` (`43558bf2bf`, Bands route) or `Alias29.U2752.images2752_low_bill (F := 1136)` (`main`, 75-pair route, deliverable **M**) | **Exact syntactic & definitional match (`rfl`)** | **YES** (true value `< 10374.924 ≤ 10375`) |
| `retain` (`F = 1136`) | `images2752_security_of_bands`, `images2752_low_bill_of_bands` (and `images2752_low_bill` at `F := 1136`) | `(∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 1136 + 123/1000` | `Tight.Bulk.retain_natural` (`src/Uniform2752LocalFourM1.lean:93`, `main`) applied to revised `directOfRows` (**Z**: `1016.574` or `1016.442 µG`) + `terminalOfRows` (**W3**: `114.847 µG`), wrapped in `retainOfRows` (**W**) | **Exact LHS match (`rfl`)**; RHS `D + T + 123/1000 ≤ 1136 + 123/1000` closes by `.trans (by norm_num)` | **YES** (`1131.421 + 0.123 ≤ 1136 + 0.123`, slack `4.579 µG`) |
| `joint` (Bands, `2530580843`) | `images2752_security_of_bands`, `images2752_low_bill_of_bands` | `2^20 * totalCost exactRows ≤ 2530580843` | `InteriorFold.Bands.joint_of_kernel` (`src/Uniform2752InteriorBandAssembly.lean:54`, `main`) / `InteriorFold.Bands.Port.fixedJoint` ([BandPort2752 §4](BandPort2752.md)) | **Exact syntactic & definitional match (`rfl`)** | **YES** (true cost `< 2224520771 ≤ 2530580843` ticks, slack `> 306M` ticks) |
| `joint` (75-pair, `2224520771` / `≤ J`) | `images2752_low_bill` (`totalCost exactRows ≤ J` with `hJ : J ≤ 4271/2`), `images2752_low_bill_of_ticks` | `2^20 * totalCost exactRows ≤ 2224520771` (or `totalCost exactRows ≤ 2224520771 / 2^20`) | `InteriorFold.Bands.Port.jointPairs` ([BandPort2752 §2](BandPort2752.md), deliverables **J1–J3**, `N := 2224520771`) via `InteriorFold.joint_of_rows` (`src/Uniform2752InteriorFoldRows.lean:83`, `main`) | **Exact match (`rfl`)** with `2^20 * totalCost exactRows ≤ 2224520771`; 1-line `le_div_iff₀` divides by `2^20` for `images2752_low_bill` | **YES** (`2220768243` band + `3752528` spill `= 2224520771 ≤ 2239234048 = (4271/2)·2^20`) |
| `late` | `images2752_security_of_bands`, `images2752_low_bill_of_bands`, `images2752_low_bill` (`L := 1144`), `images2752_low_bill_of_ticks` | `lateSum ≤ 1144` | `Physical.lateSum2752` ([LatePort2752 §2](LatePort2752.md), deliverable **L**), composing `Late.Rows.Six.weighted` (`src/LateDirectChecked.lean:134`, `main`), `Late.Rows.weightedLate`, `Late.Rows.weightedIncompleteClosed`, and `batched_late_le_cap` (`src/Uniform2752LocalFourHM1Caps.lean:43`, `main`) | **Exact syntactic & definitional match (`rfl`)** | **YES** (`1198008721 / 2^20 ≤ 1199570944 / 2^20 = 1144`, slack `1,562,223` ticks `≈ 1.490 µG`) |
| `high` / `hH1` | `images2752_security_of_bills` (`high`), `images2752_security_of_bands` (`high`), `images2752_security` (`hH1`) | `10^6 * largeBill coreHeavy ≤ 71358/100` | `HeavyBillParts.hH1_of_inputs` (or `hH1_of_rows`, `src/Uniform2752HeavyBillParts.lean:67, 114`, `main`), instantiated by `LargePort.heavy` ([LargePort2752 §4](LargePort2752.md), deliverables **H0–H3 / H**) | **Exact syntactic & definitional match (`rfl`)** | **YES** (`109·4002/4379 + 520025277/2^20 ≈ 595.551 ≤ 713.58 µG`, slack `118.029 µG`) |
| `hkg` | `images2752_security` (`SecurityClose2752.lean` only) | `∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h (_root_.Alias29.Contest.machinePrograms images2752 .keygen sk)` | `Alias29.U2752.KeygenFloor.hkg` (`src/Uniform2752KeygenPrefix.lean:596`, **already proved on `main`**) | **Exact syntactic & definitional match (`rfl`)** | **YES** (**already proved unconditionally on `main`**) |

---

### 2.1 Hypothesis `R` (the 2,752 reader, deliverable **R**)

* **Exact binder:**
  ```lean
  (R : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
    380724 ≤ Q → Q - 2 ≤ 2^127 →
      Short2755.Primary.RootGame.Alias29.External.Strong2754P.Reader2752 a Q)
  ```
* **Discharging statement and binder match:**
  * `Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.preparedReader`
    (`src/Uniform2752ReaderAssembly.lean:38`, a worker branch,
    `a226a2d37242e122c609a41b8221a7d3e81d5ca9`, audited in
    [VacuityAudit4_2752 §2](VacuityAudit4_2752.md)) takes
    `(a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ) … (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2^127) …`
    and returns **`Reader2752 a Q`**—the exact codomain of `R` (`rfl`).
  * To form the closed function `R`, the final wrapper `reader2752` (deliverable
    **R** in [LeanRemaining2752](LeanRemaining2752.md)) supplies, for each
    `(a, Q)` with `low : 380724 ≤ Q` and `hi : Q - 2 ≤ 2^127`, the physical
    inputs `D, Ut, Us, Ub, Uo, domain, ft, fs, fb, fo, rows, T, rep, hu, full, z, idle, paid, b, transfer`
    to `preparedReader` (with `rows` already supplied by `rowsPremise_any` on
    `c765509ffda2701cde69fee3c999d103707eeb1b`, `Seed.installedPath2752_gates`
    on `main` matching `b.path`, and the machine-to-grid transfer chain
    `installedWin_permuted` + `reindexed_source_price` + `reader_unusable_mass`
    on `145c97e3fcf8270e0288cfd456d2ed37d2c324ed` audited in
    [VacuityAudit3_2752 §2](VacuityAudit3_2752.md)).
* **Satisfiability / non-vacuity check:**
  * The range `380724 ≤ Q` and `Q - 2 ≤ 2^127` (`380,724 ≤ Q ≤ 2^127 + 2`) is
    the non-trivial query range left after `Narrow.security_images2752_rankStep`
    discharges `1 ≤ Q < 380724` via `hkg` (no run can complete keygen and
    verification in fewer than `380,724` calls unless keygen failed to even
    finish its prefix) and `Q - 2 > 2^127` trivially via `(Q : ℝ≥0∞) / 2^128 ≥ 1`.
  * For every adversary `a` and every `Q` in `[380724, 2^127 + 2]`, `Reader2752 a Q`
    packages an expectation functional `expectedValue (avgKeys nu (original D)) amount`
    that simultaneously upper-bounds `win a Q / biasFactor` (`Reader2752.top`,
    with `biasFactor = 1 + 1/2^80`) and is bounded by the `point2752` meter
    envelope (`Reader2752.cmp : Comparison`). As checked in
    [VacuityAudit3_2752 §2.2](VacuityAudit3_2752.md) and
    [VacuityAudit4_2752 §2.1](VacuityAudit4_2752.md), all seven underlying
    physical reader inputs are satisfiable for `images2752` at lifetime `2^40`,
    so `R` is non-vacuously true across all `(a, Q)`.

---

### 2.2 Hypothesis `low` / `hM1` and its three components (`retain`, `joint`, `late`)

#### Top-level `low` / `hM1` (deliverable **M**)

* **Exact binder:**
  ```lean
  (low : 10^6 * (5713/4002 : ℚ) *
    Short2755.Primary.RootGame.Alias29.Reentry.tableCost
      Short2755.Primary.RootGame.Alias29.Reentry.repairRate ≤ 10375)
  ```
  (`low` in `images2752_security_of_bills` is syntactically and definitionally
  identical to `hM1` in `SecurityClose2752.images2752_security` and
  `Narrow.security_images2752_rankStep`.)
* **Discharging statements and binder match:**
  1. **Bands balance route (`43558bf2bf6cd8dc4d7a88a1ebf026047736d840`):**
     `Alias29.U2752.images2752_low_bill_of_bands` (`src/LowBalance2752.lean:10`)
     has conclusion
     `10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375`—an **exact (`rfl`)
     match**—and is already applied directly inside
     `images2752_security_of_bands`.
     * *Why `LowBalance2752` uses `hM1_of_balance` rather than `images2752_low_bill`:*
       In `images2752_low_bill` (`hM1_of_fold`, `src/Uniform2752LocalFourHM1Fold.lean:45`),
       each cap is checked separately (`F ≤ 1432`, `J ≤ 4271/2 = 2135.5`,
       `L ≤ 1144`). The per-case Bands tick total
       `2530580843 / 2^20 ≈ 2413.349956 µG` exceeds `2135.5 µG`, but setting
       `F = 1136` and `L = 1144` satisfies the single sum condition
       `F + J + L ≤ 47115/10` of `hM1_of_balance`:
       `1136 + 2530580843 / 2^20 + 1144 = 4921334123 / 2^20 ≈ 4693.349956 ≤ 4711.5 = 4940365824 / 2^20`
       (`19,031,701` ticks = **`18.150044 µG`** of balance slack, verified in
       `LowBalance2752.lean:19` by `decide +kernel`).
  2. **75-pair affine route (`main`):**
     `Alias29.U2752.images2752_low_bill` (`src/SecurityClose2752.lean:45`,
     deliverable **M**) also has the **exact (`rfl`) conclusion**
     `10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375`, and closes at
     `F := 1136 ≤ 1432`, `J := 2224520771 / 2^20 ≈ 2121.468326 ≤ 4271/2`,
     `L := 1144 ≤ 1144` (`310.031674 µG` of balance slack).
* **Satisfiability / scale check on `low`:**
  * By `lowCharge_eq` (`src/Uniform2752LocalFourHM1.lean:18`), at sheet scale
    `S.scale = 5713/4002`,
    `10^6 * (5713/4002) * tableCost repairRate = lowCharge S = charge S (smallBill pairedRate) + charge S (smallBill deepRate)`.
  * `paired_candidate` (`src/Uniform2752PhysicalFour.lean`) already proves on
    `main` that `charge S (smallBill pairedRate) ≤ (5713/4379) * (2786815191 / 10^6) ≈ 3635.7927 µG`,
    and at any `(F, J, L)` with `F + J + L ≤ 4711.5` (`ℓ ≤ 4720.822`),
    `fold_charge_figure` (`src/Uniform2752LocalFourHM1Fold.lean:60`) proves
    `lowCharge S ≤ 108096324908263 / 10419000000 ≈ 10374.923208 < 10375`
    (headroom `0.076792` ledger units at the `4711.5` boundary, and `> 25.8`
    ledger units at the actual `Bands` figures). Thus `low` / `hM1` is strictly
    true.

---

#### 2.2a Component `retain` (deliverables **Z, W1–W4, W**)

* **Exact binder in `images2752_security_of_bands` / `images2752_low_bill_of_bands`:**
  ```lean
  (retain : (∑ i : Fin 26,
    Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.retainedAt i) ≤
      1136 + 123/1000)
  ```
* **Discharging statement and binder match:**
  * On `main`, `Tight.Bulk.retain_natural` (`src/Uniform2752LocalFourM1.lean:93`)
    proves:
    ```lean
    theorem retain_natural {unit : ℕ} (hu : 0 < unit) {D T : ℚ}
        (direct : directPrice unit
          (fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d) ≤ D)
        (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T) :
        (∑ i : Fin 26, retainedAt i) ≤ D + T + 123/1000
    ```
  * The symbol `retainedAt` in `retain_natural` resolves to
    `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.retainedAt`
    (`src/Uniform2754FinalLoads21.lean`)—**definitionally identical (`rfl`)** to
    `Ordinary2754.retainedAt` in `SecurityBands2752.lean`, `LowBalance2752.lean`,
    and `SecurityClose2752.lean`.
  * At `unit = 2^500` (`hu : 0 < 2^500`), deliverables **Z** and **W1–W4** supply
    `direct` (`D = 1016573717 / 10^6` via `PairRows` in
    [GroupedPair2752 §1](Uniform2754WorkerThreeGroupedPair2752.md), or
    `D = 1016442277 / 10^6` via `SatRows` in
    [RetainSat2752 §1](Uniform2754WorkerThreeRetainSat2752.md)) and `terminal`
    (`T = 114847216979 / 10^9` via `RefinedRows` in
    [WalkBill2752 §1](Uniform2754WorkerThreeWalkBill2752.md)). Then deliverable
    **W** (`retainOfRows`) closes `(∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000`
    by `(retain_natural hu direct terminal).trans (by norm_num)`, matching the
    `retain` binder of `images2752_security_of_bands` and
    `images2752_low_bill_of_bands` **verbatim**.
* **Satisfiability check — and flag on `SecurityClose2752.images2752_low_bill_of_ticks`:**
  * By `retained_exact` (`src/Uniform2752LocalFourRetained.lean:27`),
    `(∑ i : Fin 26, retainedAt i) = 10^6 * tableCost actualFour` (so the sum is
    already in `µG`, matching `1136 + 123/1000`).
  * **At `F = 1136` (`SecurityBands2752` / `LowBalance2752`, and `images2752_low_bill` at `F := 1136`): PASS.**
    Combining the updated direct bounds with the corrected `RefinedGate` natural
    Walk terminal sum (`114.847216979 µG`, `aa8545814`) gives:
    * Grouped-pair route (`50f267d1e`):
      `1016.573717 + 114.847216979 = 1131.420933979 ≤ 1136` (slack **`4.579066 µG`**);
    * Direct `RetainSat` route (`193159894`):
      `1016.442277 + 114.847216979 = 1131.289493979 ≤ 1136` (slack **`4.710506 µG`**);
    * Grouped-pair + `Warm` terminal allowance (`117.578906 µG`):
      `1016.573717 + 117.578906 = 1134.152623 ≤ 1136` (slack **`1.847377 µG`**).
    *(Note: the older coarse `RetainGrid2752` figure `1029.945644 µG` cited in
    `LeanRemaining2752.md` row Z/W was paired with the superseded `105.096406 µG`
    Walk sum; with the corrected `114.847217 µG` Walk sum, `1029.945644 + 114.847217 = 1144.792861 > 1136`,
    so row **Z** must use `GroupedPair2752` or `RetainSat2752`, both of which fit
    under `1136` with `> 4.5 µG` to spare.)*
  * **Flag on `SecurityClose2752.images2752_low_bill_of_ticks` (`F = 102328/100 = 1023.28`):**
    `images2752_low_bill_of_ticks` (`src/SecurityClose2752.lean:56`) hardcodes
    `retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 102328/100 + 123/1000`,
    which came from adding the *uncontracted* `P(Z) = directPrice (2^500) jointTable ∈ [918.182971292, 918.182971296]`
    ([RetainDelta2752](RetainDelta2752.md)) to the *superseded* `PairUnit` Walk
    sum `105.096406426` (`918.182972 + 105.096406426 = 1023.279378 ≤ 1023.28`).
    With the corrected `RefinedGate` Walk sum `114.847216979`, even the
    uncontracted `retain_natural` majorant is
    `918.182971292 + 114.847216979 = 1033.030188271 > 1023.28`. Hence **no
    `retain_natural` worker proof can discharge the `retain` premise of
    `images2752_low_bill_of_ticks`**. That helper is unused by
    `SecurityBands2752` (which uses `F = 1136`) and unused by
    `LeanRemaining2752.md` row **M** (which calls `images2752_low_bill` at
    `F = 1136`), so `images2752_security`, `images2752_security_of_bills`, and
    `images2752_security_of_bands` are completely unaffected.

---

#### 2.2b Component `joint` (deliverables **J1–J3** or `Bands.joint_of_kernel`)

* **Exact binder in `images2752_security_of_bands` / `images2752_low_bill_of_bands`:**
  ```lean
  (joint : 2^20 *
    Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤
        2530580843)
  ```
* **Discharging statements and binder match:**
  1. **Direct match for `images2752_security_of_bands` (`2530580843` ticks):**
     On `main`, `InteriorFold.Bands.joint_of_kernel`
     (`src/Uniform2752InteriorBandAssembly.lean:54`) proves:
     ```lean
     theorem joint_of_kernel {f : Kernel} {sched : Schedule}
         (pos : …) (dom : …) (hf : Sound f sched) (cert : Certified f) :
         2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
           Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
     ```
     Its conclusion is **syntactically and definitionally identical (`rfl`)** to
     the `joint` binder of `images2752_security_of_bands` and
     `images2752_low_bill_of_bands` (also wrapped as `fixedJoint` in
     [BandPort2752 §4](BandPort2752.md) from `Covers p`, `Sound`, and
     `Certified f` against the already-landed `bandsAt` tables in
     `src/Uniform2752InteriorBandTicks.lean`).
  2. **75-pair affine supplier (`2224520771` ticks, deliverables J1–J3):**
     `InteriorFold.Bands.Port.jointPairs` ([BandPort2752 §2](BandPort2752.md),
     built on `InteriorFold.joint_of_rows` in `src/Uniform2752InteriorFoldRows.lean:83`
     on `main`) proves `2^20 * totalCost exactRows ≤ 2224520771` without needing
     the 9,704 per-case `Certified` comparisons against `bandsAt`.
     * For `images2752_security_of_bands` (`2530580843`), any proof of
       `2^20 * totalCost exactRows ≤ 2224520771` immediately discharges `joint`
       via `.trans (by decide +kernel : (2224520771 : ℚ) ≤ 2530580843)`.
     * For `SecurityClose2752.images2752_low_bill` (`totalCost exactRows ≤ J`
       with `hJ : J ≤ 4271/2`), dividing by `2^20 > 0` (`le_div_iff₀`) yields
       `totalCost exactRows ≤ 2224520771 / 2^20 ≤ 4271/2` (`14,713,277` ticks
       below `2135.5 · 2^20 = 2,239,234,048`).
* **Satisfiability / scale check:**
  * By `ticks_eq` (`src/Uniform2752InteriorFoldSum.lean`, used in
    `joint_of_rows`),
    `2^20 * totalCost exactRows = ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val + 1 then 2^20 * 10^6 * weightW k (i.val + 1) * prob (i.val + 1) (interiorD k (i.val + 1)) else 0`.
    Thus `totalCost exactRows` is already in `µG` (carrying the `10^6` factor),
    and `2^20 * totalCost exactRows` is in ticks (`2^-20 µG`).
  * Both caps (`2,224,520,771` affine-pair ticks = `2,220,768,243` band ticks +
    `3,752,528` spill ticks, and `2,530,580,843` original `bandsAt` ticks) are
    valid upper bounds on the true 75-pair interior sum, so `joint` is
    satisfiable with over `306,060,072` ticks (`291.88 µG`) of extra headroom
    in the Bands statement.

---

#### 2.2c Component `late` (deliverable **L**)

* **Exact binder:**
  ```lean
  (late : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144)
  ```
* **Discharging statement and binder match:**
  * In [LatePort2752 §2](LatePort2752.md) (deliverable **L**), inside namespace
    `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical`:
    ```lean
    theorem lateSum2752 : lateSum ≤ 1144
    ```
  * Its conclusion is **syntactically and definitionally identical (`rfl`)** to
    the `late` binder of `images2752_security_of_bands`,
    `images2752_low_bill_of_bands`, `images2752_low_bill_of_ticks`, and
    `images2752_low_bill` (at `L := 1144`, `hL := le_rfl`).
  * Almost the entire proof chain is already on `main`:
    * `Late.Rows.Six.verified` and `Late.Rows.Six.weighted`
      (`src/LateDirectChecked.lean:130, 134`) verify all loads `7..28` and
      reduce `Late.Rows.pooled Late.direct ≤ 723609753` to the 12 low-load
      (`q = 3..6`, `k ∈ {0, 1, 2}`) inequalities `lo2752`, whose 12 parametric
      suppliers (`totalTrace3U16 16`, …, `totalLeanOnly6U64 16`) are also on
      `main`;
    * `Late.Rows.weightedLate` (`src/Uniform2754ChainLateProofDpWeightedClose.lean`)
      and `Late.Rows.weightedIncompleteClosed`
      (`src/Uniform2754ChainLateProofDpIncompleteClosed.lean`) combine the
      direct (`≤ 723,609,753`), projection (`≤ 89,609,654`), and incomplete
      (`≤ 384,789,314`) tick totals to give
      `Edge.late * 10^6 ≤ batchedTargets.late`;
    * `batched_late_le_cap : (1199570944 : ℚ) / 2^20 ≤ 1144`
      (`src/Uniform2752LocalFourHM1Caps.lean:43`) closes `lateSum ≤ 1144` since
      `lateSum = Edge.late * 10^6` (`src/Uniform2752LocalFourM1.lean:24`) and
      `batchedTargets.late = 1199570944 / 2^20 = 1144`.
* **Satisfiability / scale check:**
  * `lateSum` is defined as `Edge.late * 10^6` (`µG`), matching `deep_le`
    (`src/Uniform2752LocalFourM1.lean:30`).
  * The pooled tick sum is `723,609,753 + 89,609,654 + 384,789,314 = 1,198,008,721`
    ticks (`≈ 1142.510150 µG`), strictly below `1144 · 2^20 = 1,199,570,944`
    ticks by **`1,562,223` ticks (`1.489850 µG`)**. Thus `lateSum ≤ 1144` is
    strictly true.

---

### 2.3 Hypothesis `high` / `hH1` (the heavy bill, deliverables **H0–H3, H**)

* **Exact binder:**
  ```lean
  (high : 10^6 *
    Short2755.Primary.RootGame.Alias29.Reentry.largeBill
      Short2755.Primary.RootGame.Alias29.Reentry.coreHeavy ≤ 71358/100)
  ```
  (`high` in `images2752_security_of_bills` and `images2752_security_of_bands`
  is syntactically and definitionally identical to `hH1` in
  `SecurityClose2752.images2752_security` and
  `Narrow.security_images2752_rankStep`.)
* **Discharging statement and binder match:**
  * On `main`, `Short2755.Primary.RootGame.Alias29.Reentry.HeavyBillParts.hH1_of_rows`
    and `HeavyBillParts.hH1_of_inputs` (`src/Uniform2752HeavyBillParts.lean:51, 88`)
    conclude:
    ```lean
    10^6 * largeBill coreHeavy ≤ 71358/100
    ```
    in the exact same `Short2755.Primary.RootGame.Alias29.Reentry` namespace,
    and `LargePort.heavy` ([LargePort2752 §4](LargePort2752.md), deliverable
    **H**) instantiates `hH1_of_inputs` with `Rp := rp`, `A := keepAll` (`True`),
    and empty helper sets `B₁..B₄ := ∅` to produce the closed theorem
    `10^6 * largeBill coreHeavy ≤ 71358/100`—an **exact (`rfl`) match** to the
    `high` / `hH1` binder.
* **Satisfiability / scale check:**
  * By `coreSplit` (`src/Alias29Balance.lean`),
    `largeBill coreHeavy = largeBill (during bothRate) + largeBill (during deepRate)`
    (unscaled expectation, so `10^6 * largeBill coreHeavy` is in `µG`, and
    `71358/100 = 713.58 µG` is the unscaled heavy cap of `point2752` before
    sheet scaling).
  * `HeavyBillParts.both_le` (`src/Uniform2752HeavyBillParts.lean:44`, already
    proved unconditionally on `main` from `Caps.Duo.scheduled109`) proves
    `10^6 * largeBill (during bothRate) ≤ 109 * 4002 / 4379 ≈ 99.615894 µG`.
  * Across the four disjoint deep row ranges (`q ≥ 46` sweep: `1,199,707 + 4,037,459 + 47,150 = 5,284,316` ticks;
    `q < 46` early dates `0..25`: `388,974,387 ≤ 390,189,042` ticks, `+ 303,597 = 390,492,639` ticks;
    `q < 46` middle dates `26..35`: `9,256,927 + 21,242 = 9,278,169 ≤ 9,286,386` ticks;
    `q < 46` final dates `36..43`: `108,970,753 ≤ 114,961,936` ticks),
    `large_note` (`src/Uniform2752LargeCut.lean` on `main`) bounds
    `10^6 * largeBill (during deepRate) ≤ 520025277 / 2^20 ≈ 495.934751 µG`.
  * Summing the two parts gives
    `10^6 * largeBill coreHeavy ≤ 109 * 4002 / 4379 + 520025277 / 2^20 ≈ 595.550645 µG ≤ 713.58 µG`,
    leaving **`118.029355 µG`** of positive slack (verified by `norm_num` in
    `HeavyBillParts.lean:71`). Thus `high` / `hH1` is strictly true.
