# Source Audit and Row-7 Counted-Fee Reduction for `R.13.3` (`ReaderInstalledSuffixBill2752`)

## 0. Verdict and Scope

- **Leaf**: `R.13.3` — `ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_spec`
- **Reviewed revision**: `0f43ad445d5aebfb71066a52a2993d881ea73d04` (`origin/bramcohen/neon-3-reader-44-45`), checked against checklist `5e1514e333`, consumer `Uniform2752ReaderInputs2752.boundsOpenOfInputs` (`R.13.ASM`), `Uniform2752NoncePaidBase` (`d483a0a17f` / `17b738a508`), `ReaderRemainingAudit2752.md`, `ReaderDeskFloor2752.md` (`#580`), and `ReaderC2Repair2752.md` (`#587`).
- **Source audit verdict**: **`SOUND as a conditional reducer`** (`ConcreteDirectSpec a Q low hi sel proj S → RemainingReaderHypotheses a Q sel proj S`), with **zero** `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, or custom axioms (`#print axioms remainingReaderHypotheses_of_spec` is present at line 454). No VM build receipt is claimed here.
- **Status of the C2 `AT RISK` flag and remaining open premises**:
  1. The reducer itself does **not** instantiate `proj` at `defaultTagLeafProjection`; `proj` and `S` are jointly quantified parameters coupled by `spec.h_suffix_fee` and `spec.h_suffix_hit`. (Moreover, as noted in `ReaderRemainingAudit2752.md`, `defaultTagLeafProjection` does not even yield identically zero `suffixFee` at `Q = 7` because `act` branches on `frame r` and `r = padding` before consulting `classify`, charging `blank 6` with fee `floorQ = 2^-128 > 0` on `PhysicalTag.tree`'s `3,115,008`-read padding; however, `defaultTagLeafProjection` pays `0` and marks nothing on unframed non-padding non-`Form` misses, so the concrete `R.12.ASM` producer must supply a genuine priced desk rather than `defaultTagLeafProjection`.)
  2. `ConcreteDirectSpec` still leaves **21 open structure fields** (catalogued in §2.2), of which **5 belong to `R.13.3` / `R.12.ASM` suffix coupling** (`η_ev`, `h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`), plus the pending **`paidBase` signature migration** (`d483a0a17f` / `17b738a508`).
  3. Section 3 gives the worked mathematical reduction (verified deterministically by `docs/reduction/scripts/ReaderSuffixBillAudit2752.py` against `src/` on `origin/main`) replacing raw `h_suffix_fee` and `h_suffix_hit` by `PhysicalTag.covers` on the uniform row-7 priced desk (`#580` / `#587`), **preserving `LiveFees.installedFee` and `LiveFees.installed_budget` unchanged** via `(actionTable2752 k.row).fee ≤ floorQ` for all 8 `LiveKind` constructors.

Reproduce all rate, capacity, `LiveKind` fee, and `act`/`proposed` step checks from `origin/main` via:
```sh
python3 -I -B docs/reduction/scripts/ReaderSuffixBillAudit2752.py
python3 -I -B tools/replay_notes.py ReaderSuffixBillAudit2752
```

---

## 1. Line-by-Line Source Audit of `remainingReaderHypotheses_of_spec` (`0f43ad445d`)

At `0f43ad445d:src/ReaderInstalledSuffixBill2752.lean:279-454`, `remainingReaderHypotheses_of_spec` constructs every field of `Uniform2752ReaderInputs2752.RemainingReaderHypotheses a Q sel proj S` (matching the exact binder order and types expected by `boundsOpenOfInputs` in `R.13.ASM`):

1. **`fee`, `η`, and `idle` (lines 354–362)**:
   - Sets `fee := LiveFees.installedFee S.B GD` and `η := spec.η_ev`.
   - When `gridTag ... i = none`, `spec.h_usable_tag i hnone` yields `¬ S.B.usable i.1` (so `installedFee = 0` by `dif_neg`) and `spec.h_η_off i hnone` yields `¬ spec.η_ev ...` (so `ind η = 0`), proving `0 + 0 = 0`.
2. **`hfee` and `hη` (lines 363–374)**:
   - When `gridTag ... i = some b`, `S.idle_of_unusable` gives `hu : S.B.usable i.1` by contradiction (`none = some b`).
   - Unfolding `installedFee` at `hu` gives `rowFee (LiveFees.r6Row S.B GD ⟨i.1, hu⟩) (Q - 6)`.
   - `spec.h_suffix_fee b₀ b i hu htag` gives `rowFee ... ≤ s.rateSum g u`, and `ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hcost)` composed with `ReaderCharge.cast_sum_le _ univ` yields `castQ (fee i.1 i.2.1 i.2.2) ≤ s.suffixFee u.2.2 { terminalCore with otherBad := false }`.
   - `spec.h_suffix_hit b₀ b i htag hηi` yields `s.marked g u`, which is definitionally `signal g (s.terminalCore g u) ∨ s.suffixHit u.2.2 (s.cleanCore g u)` (`src/Uniform2752ReaderBill.lean:35`).
3. **Walk, release, and `IssuedEvidence` fields (lines 299–333, 375–411)**:
   - Sets `GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back` and `Tf := WalkGates.installedTf ...`, with `hΔ` and `hgate` proved unconditionally by `installedGridData_Δ` and `installedGridData_gate` (`R.13.5.1`).
   - Builds `issuedEv : IssuedEvidence ...` via `issuedEvidence_of_direct` (`R.13.4.3`) from `spec.{h_catalog, h_act_sub, h_excl, h_prod}`.
   - Discharges `x1`, `hX`, `fits`, `hIL` from `WalkGates.{installedScore_le_one, installedScore_le_keep, installedFits, installedHIL}` and `xsA`, `yA`, `so`, `signal` from `WalkGates.release_of_pair` (`VerifierRelease.release_pair`) applied to `spec.h_machine` (`R.13.5.1`).
4. **Live-fee and `fibre_hits` fields (lines 391–399, 412–430)**:
   - Uses `LiveFees.installed{D0, M, A, H0, Z, Hu, Star, Jx}` with unconditional `installed_hD0..j0` and `installed_budget S.B GD hΔ` (`R.13.5.2`), plus `LiveFees.{eD, eM, eA}_of_fibre_hits` applied to `spec.{famD, famM, famA}` (`R.13.6.2`).
5. **Population residual fields (lines 334–353, 431–452)**:
   - Proves `hI_pop` via `(SignedRow.countedPopulation ...).1` from `spec.{h_direct_agree, upper_basis, h_upper_rows, h_rank_ev}` + `issuedEv` + `S.count`.
   - Proves per-`ω` `hKb` via `WalkGates.drawCharge_at` + `runCopy` on the shared `S.back` (soundly avoiding post-summation averaging, matching `ReaderRemainingAudit2752.md` C3).
   - Proves `hL_pop` via `WalkGates.hL_pop_of_localPool (by omega)` (`380724 ≤ Q → 6 ≤ Q`) from `spec.{UsE, L_ev, hUsE, hL_off, Nonterm, PairEv, hcovL, hntL, hpairL}` (`R.13.7`).

---

## 2. Checklist Reconciliation and Open Premise Inventory

### 2.1 Checklist Premise Edges and `paidBase` Signature (`5e1514e333`)

1. **Checklist edges on `R.13.3`**: `docs/lean/checklist.toml` (`5e1514e333`) records `premises = ["R.12.ASM", "R.13.2.2", "R.13.5.1"]`. In actual Lean imports and term references at `0f43ad445d`, `ReaderInstalledSuffixBill2752` also directly calls:
   - **`R.13.4.3`** (`Uniform2752NonceProducedAgreement2752.issuedEvidence_of_direct`, transitively `R.13.4.2`),
   - **`R.13.5.2`** (`ReaderInstalledLiveFees2752`),
   - and inline discharges the `hI_pop`, `hKb`, `hL_pop` fields tracked on **`R.13.7`** (taking `R.13.6.2`'s `famD/M/A` and `R.13.7`'s `DirectAgreement`/`UpperRows`/`RankEvidence`/`Nonterm`/`PairEv` data in `ConcreteDirectSpec`).
2. **Pending `paidBase` signature migration (`d483a0a17f` / `17b738a508`)**:
   Per `docs/reduction/NoncePaidBaseChecklist2752.md`, `ConcreteDirectSpec`, `remainingReaderHypotheses_of_spec`, `RemainingReaderHypotheses`, and `boundsOpenOfInputs` must scope `(input : ShrincsGolf.Input legacy2752.sizes .sign)` before `sel`, set `C := PaidCylinder.paidBase hb input`, and pass `(fun _ _ => Ut₀ hb C)` .. `(fun _ _ => Uo₀ hb C)` to `W2752` and `tagInputs2752`. That change is purely mechanical across the binder headers of `Uniform2752ReaderInputs2752` and `ReaderInstalledSuffixBill2752` (`0` proof changes inside `remainingReaderHypotheses_of_spec`).

### 2.2 Complete Inventory of Open Fields in `ConcreteDirectSpec` (21 Fields)

| Group / Owning Leaf | Fields in `ConcreteDirectSpec` | Role |
| :--- | :--- | :--- |
| **Suffix desk & tag coupling (`R.13.3` + `R.12.ASM`)** | `η_ev`, `h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit` | Idle-tag usability, `η` off-tag vanishing, `rowFee ≤ s.rateSum g u`, and `η → s.marked g u` (§3 reduces `h_suffix_fee` + `h_suffix_hit` to step count + row-7 visible-key membership) |
| **Mask & receipt agreement (`R.13.4.2`, `R.13.4.3`)** | `h_catalog`, `h_act_sub`, `h_excl`, `h_prod` | Feed `issuedEvidence_of_direct` (`routedRows`, active-subset-accepted, `MaskExcludes`, `ProducedAgreement`) |
| **Verifier release (`R.13.5.1`)** | `h_machine` | Supplies `Machine` + `Installed` on surviving `Keep` runs for `release_of_pair` |
| **Fibre-hit partitions (`R.13.6.2`)** | `famD`, `famM`, `famA` | Supply `FibreHitFamily` / `MiddleFibreFamily` partitions and counts for `eD`, `eM`, `eA` |
| **Population residuals (`R.13.7`)** | `h_direct_agree`, `upper_basis`, `h_upper_rows`, `h_rank_ev`, `L_ev`, `UsE`, `hUsE`, `hL_off`, `Nonterm`, `PairEv`, `hcovL`, `hntL`, `hpairL` | Feed `countedPopulation` (`hI_pop`) and `hL_pop_of_localPool` (`hL_pop`) |

---

## 3. Worked Mathematical Reduction for `h_suffix_fee` and `h_suffix_hit` (Keeping `installedFee` Unchanged)

`ReaderC2Repair2752.md` (`#587`) and `ReaderDeskFloor2752.md` (`#580`) propose replacing raw `h_suffix_fee` / `h_suffix_hit` by counted `floorQ` fees and row-7 visible-key target sets `L`. Below we verify that this reduction composes **directly with `PhysicalTag.covers` (`src/Uniform2752ReaderCoverage.lean:66`) and `LiveFees.installedFee` (`src/ReaderInstalledLiveFees2752.lean:119`) without changing `installedFee` or `installed_budget`**.

### 3.1 Uniform Row-7 Priced Desk and Unconditional `PrefixBudget` (`usesAt ≤ 1`)

Fix tag `b : tg.T.B` and let `p_b := proj.panels D tg.T b = (proj.leaf b).physical`, `pg := machinePrograms images2752`, `q := Q - 2` (`4 ≤ q` since `380724 ≤ Q`), and `c_b := seedBid (proj.desk b).quote`.
By `panels_cls` (`src/Uniform2752ReaderPanels.lean:72`):
$$p_b.\text{cls} = (\lambda \_ \Rightarrow c_b) \quad (\text{by } \texttt{rfl}).$$

Assume `(proj.desk b).bid` uses row `7` with `active = true` at every non-`Form` query:
$$(proj.\text{desk } b).\text{bid}(\text{es}_{\text{ann}}, r) = \langle 7,\; \text{true},\; \lambda w \Rightarrow w \in L(b, \text{es}_{\text{ann}}, r) \rangle,$$
where each target set `L(b, es_ann, r) : Finset Answer` satisfies the row-7 capacity bound (`src/Uniform2752ReaderIncidence.lean:24`):
$$|L(b, \text{es}_{\text{ann}}, r)| \le 2^{256} \cdot \text{physicalCap}(7) = 2^{71} \cdot \lfloor (2^{64} + 134) / 135 \rfloor = 322{,}638{,}096{,}043{,}556{,}469{,}568{,}787{,}138{,}910{,}193{,}975{,}296.$$

Inspecting `offerAt j := proposed padding c_b (p_b.walkViews pg a g u j)` (`src/Uniform2752ReaderProposal.lean:33`, `src/Uniform2752ReaderSeedBid.lean:36`) for every `j : Fin (Q - 6)` (`q - 4 = Q - 6`):

| `p_b.walkViews pg a g u j` | Branch in `proposed padding c_b` | Resulting `Bid` | `rate.k` | `rate.fee` |
| :--- | :--- | :--- | ---: | :--- |
| `none` | `none` | `silentBid 11` | `0` | `0` |
| `some ((.done _, _), _)` or `some ((.sign _ _, _), _)` | non-`ask` | `silentBid 0` | `1` | `0` |
| `some ((.ask r _, es), rel)` with `(frame r).isSome = true` | framed read | `silentBid 0` | `1` | `0` |
| `some ((.ask r _, es), rel)` with `frame = none`, `r = padding` | padding read (`r = padding` precedes `cached`!) | `silentBid 6` | `1` | `floorQ` |
| `some ((.ask r _, es), rel)` with `frame = none`, `r ≠ padding`, `(cached r es).isSome = true` | cached non-padding read | `silentBid 0` | `1` | `0` |
| `some ((.ask r _, es), rel)` with `frame = none`, `r ≠ padding`, `cached = none`, `Form r` | `seedBid` `if Form r` | `silentBid 6` | `1` | `floorQ` |
| `some ((.ask r _, es), rel)` with `frame = none`, `r ≠ padding`, `cached = none`, `¬ Form r` | `(proj.desk b).bid ((Panel.strip es).map unpackEntry) r` | `⟨7, true, (· ∈ L ...)⟩` | `1` | `floorQ` |

**Consequence 1 (Zero saved-tick links needed in `PhysicalTag.covers`)**:
In all 7 cases, `p_b.usesAt pg a g u c_b j = (offerAt j).rate.k ∈ {0, 1}`, so `usesAt j - 1 = 0` identically. Therefore `Fin (usesAt j - 1)` is empty (`Fin.elim0`), and `link := fun _ t => t.elim0` discharges `saved` and `once` in `PhysicalTag.covers` **unconditionally**.

**Consequence 2 (Exact counted `rateSum` and sandwich with `installedFee`)**:
Let `A(b, g, u) : Finset (Fin (Q - 6))` be the filter of suffix indices `j : Fin (Q - 6)` in rows 4, 6, or 7 of the table above (present unframed `ask r` with `r = padding ∨ cached r es = none`). Every `j ∈ A(b, g, u)` pays `floorQ = 2^-128` and every `j ∉ A(b, g, u)` pays `0`, so:
$$\sum_{j : \text{Fin}(Q - 6)} (p_b.\text{offerAt } pg\; a\; g\; u\; c_b\; j).\text{rate.fee} = |A(b, g, u)| \cdot \text{floorQ}.$$
On the installed side (`src/ReaderLiveFees2752.lean:155-157`), every classified `k : LiveKind` maps to `k.row ∈ {1, 2, 6, 7, 8, 9, 10}`, and every one of those 7 rows has `(actionTable2752 k.row).k = 1` (verified in `ReaderSuffixBillAudit2752.py`), so `(actionTable2752_valid k.row).2.1` gives:
$$k.\text{charge} \le (\text{actionTable2752 } k.\text{row}).\text{fee} \le 1 \cdot \text{floorQ} = \text{floorQ},$$
while unclassified steps (`r6Kind = none`) use `r6Row = 0` with `fee = 0`. Letting `J_r6(ω) := (Finset.range (Q - 6)).filter (fun n => (LiveFees.r6Kind S.B GD ω n).isSome)`, we obtain the two-sided sandwich:
$$\text{budget LHS}(\omega, a', s') \le \text{LiveFees.installedFee}(S.B, GD, \omega.1, a', s') \le |J_{r6}(\omega)| \cdot \text{floorQ}.$$
Thus **a single step-count inequality `|J_r6 ⟨i.1, hu⟩| ≤ |A(b, g, u)|`** (or `rowFee (r6Row S.B GD ⟨i.1, hu⟩) (Q - 6) ≤ |A(b, g, u)| * floorQ`) implies `h_suffix_fee` via `PhysicalTag.covers`, **with zero changes to `LiveFees.installedFee` or `LiveFees.installed_budget`**.

**Consequence 3 (Visible-key target membership implies `h_suffix_hit`)**:
Let `V(b, g, u) ⊆ A(b, g, u)` be the filter of suffix indices `j : Fin (Q - 6)` in the final row of the table above (`frame r = none`, `r ≠ padding`, `cached r es = none`, `¬ Form r`), with visible key `key(j) := ((Panel.strip es).map unpackEntry, r)`. At any `j ∈ V(b, g, u)`, `offerAt j = ⟨7, true, fun w => w ∈ L(b, key(j))⟩`, whose cardinality bound `|L(b, key(j))| ≤ 2^256 * physicalCap 7` holds by the desk invariant. Hence by `PhysicalTag.covers`:
$$\Bigl(\eta(i) \to \text{signal } g\; (s.\text{terminalCore } g\; u) \lor \exists j \in V(b, g, u),\; u.2.2(\text{Suffix.idx } j) \in L(b, \text{key}(j))\Bigr) \implies (\eta(i) \to s.\text{marked } g\; u).$$

### 3.2 Sizing of Optional Follow-Up Lean Helper (If Requested for `R.13.3` + `R.12.ASM` Wiring)

- **Helper lemma `covers_of_row7_desk`** (in `ReaderInstalledSuffixBill2752.lean` or `ReaderRow7Suffix2752.lean`, paired with the `paidBase` binder update of `NoncePaidBaseChecklist2752.md`):
  - **Source size**: `+3,500 to +5,500 B` raw (`~90–130` lines) Estimated.
  - **Checking time / RAM**: `+2 to +5 kernel s`, `~0.70–0.80 GiB` single-child RSS Estimated.
  - **Certified value delta**: `0` (`FAILURE` / `502029` unchanged).
