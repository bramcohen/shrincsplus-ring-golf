# Concrete 4-Stage Coupling on the Enlarged Joint Product (`CERT.3.2.6.C`) — `ConcreteStageCoupling2752`

## 0. Purpose, Quarter-Site-11 Resolution, and Reproducibility

Checklist leaf **`CERT.3.2.6.C`** (`SignLogCapMomentCoupling2752.hcouple_4stages`, Step Census `7.8.5.5.1–4`, `7.8.7`) connects the concrete signing-moment trace (`SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` / `SignLogCapMomentFreshChain2752.fresh_hit_chain_s3` on `origin/bramcohen/neon-1-moment78` @ `8e9ad14dcf`) to the four verified search-price theorems (`owner_ideal_bound` and `ht{0,1,2}_salt_step_density_bound`).

Three independent reviews on `origin/main` and `astra-w17` exposed concrete obstructions to instantiating `8e9ad14dcf`'s purely-physical-`Good` interfaces (`owner_hcouple_concrete` in `SignLogCapMomentOwnerCouple2752.lean` and `ht{0,1,2}_hcouple_concrete` in `SignLogCapMomentHTCouple2752.lean`) via an observed-query-only swap schedule:
1. **`astra-w17`'s Quarter-Site-11 Installed-Fixture Witness (`OwnerStageUnusedSlots2752.md` @ `6dbb9d3b56`)**: On the installed successful control run (`SignLogFixedCover2752`, scan `57,661`, column `410`, halt at PC `0x74bc` after `547,853,695` steps), quarter site `11` (`row = 1, site = 11`) issues only **3** quarter chains (`nonces = 0, 1, 2`, `3` calls at each unary degree `7..0`), leaving **quarter tip ordinals `3` and `4` unvisited**. Under any observed-query-only schedule `stepReq`, unvisited ordinals `(11, 3)` and `(11, 4)` keep their initial values `ω₀(11, 3)` and `ω₀(11, 4)` (`coupleRun_unused`). Setting `ω₀(11, 3) = ω₀(11, 4) = 0` forces `merkleNodeOf` to collide on that `.tip 5` list, falsifying `Goodn merkleNodeOf rsd (shape w) tp.1` for **every** `spare`. Because `owner_hcouple_concrete.hdom` universally quantifies `∀ z₀ ω₀ spare, succ0 g → Good0 g → Goodn ...` with `Good0` restricted to `g : D → Ans` alone, **any `Good0` satisfying that universal implication for the observed-query-only schedule is forced to exclude the exhibited physical sample** (and every successful sample leaving two entries of any quarter tip unassigned, regardless of its observed prefix values; the single-sample fixture itself claims no lower bound on the excluded mass).
2. **Intermediate Unary-Degree & Double-Tip Scratch Coordinates (`SignLogStageDensityAudit2752.md` `#582` §2.8, `StagePrefixWitness2752.md` `#591` §2, `StageJointProduct2752.md` @ `aec708af4`)**:
   - Owner cold fills execute `8`-step unary chains (`degree 7 → 6 → ... → 0`), where degrees `7..1` (`Half w × Quarter w` in `src/Uniform2754CallsDegrees.lean`) determine the degree-`0` packet address, whereas `OwnerSite w` only indexes degree-`0` outputs.
   - `HT1` and `HT2` (`wt = 2`) execute `2`-hash double tips (`first hash → second packet → final child answer`), whereas `TreeSite sh` only indexes the single child output per leaf entry.
   - `StagePrefixWitness2752.md` §1 (`#591`) also exhibits the stopping-cut direction bug if `scanQuery ∈ readBefore tScan` (`hscan_in_tScan`) is omitted.
3. **Global vs Per-Cylinder Incoming Carry `c₀` in Owner (`OwnerStageUnusedSlots2752.md` p. 3)**: `ht{0,1,2}_hcouple_concrete` already permits a per-cylinder carry `carry : α → ℕ` (`carry a < newCT l`), whereas `owner_hcouple_concrete` quantified a single `c₀ < newCT 0` outside the cylinder sum.

This note delivers **Stages 1, 2, and 3** for `CERT.3.2.6.C`, choosing the **Enlarged Joint-Product Coupling Route (`StageJointProduct2752.md`)**, listing the exact ~1-day Lean leaves (`§1`), giving truth/confidence estimates for every non-plumbing claim (`§2`), and proving the worked math (`§3`) backed by a deterministic replay falsification & verification script (`docs/reduction/scripts/ConcreteStageCoupling2752.py`, reading only files on `origin/main`):
```sh
python3 -I -B docs/reduction/scripts/ConcreteStageCoupling2752.py
python3 -I -B tools/replay_notes.py ConcreteStageCoupling2752
```

---

## 1. Stage 1 — Chosen Route, Why It Wins, and ~1-Day Lean Leaf Decomposition

### 1.1 Route Choice: Enlarged Joint-Product Split (`(D → Ans) × Y_aux`) vs Deterministic Completion on `Unread(S_pre)`

Two sound ways resolve `astra-w17`'s quarter-site-11 unused-ordinal witness:
- **Deterministic Fixed-Order Completion (`FSOwnerCoupling2752.md` §5 / `OwnerStageUnusedSlots2752.md` §3)**: completes the partial map `Unread(S_pre) ⇀ A` after stopping to a bijection onto `A` using unissued source packets in `Unread(S_pre)`, making `Good0` a function of `g : D → Ans` alone, **provided `#A ≤ #Unread(S_pre)`** (requiring `D` to contain all `~56,000+` unissued `Wire.region` dummy packets on every cylinder).
- **Enlarged Joint-Product Split (`StageJointProduct2752.md`, CHOSEN)**: applies the already-proved polymorphic lemma `stage_succ_fail_split {X : Type} [Fintype X]` (`SignLogCapMomentStages2752.lean`) at **`X := (D → BitVec 256) × Y_aux`** (where `Y_aux` is the stage's auxiliary ordinal + scratch + spare space), pulling `E`, `succ`, and `cost` back along `Prod.fst` while letting **`GoodJoint : (D → BitVec 256) × Y_aux → Prop`** test goodness on the coupled uniform output `(ω_coupled, spare)`.

**Why the Enlarged Joint-Product Route is strictly better for `CERT.3.2.6.C`**:
1. **Zero `#A ≤ #Unread(S_pre)` cardinality or dummy-packet requirement on `D`**: works for **any** finite domain `D : Finset Query` covering the actual bounded RISC-V queries (`ordinalCoupleEquiv` is already a bijection on `(Unread(S_pre) → Ans) × (I_full → Ans)` for arbitrary `D` and `I_full`).
2. **Outer physical interface of `hstage0..3` is 100% unchanged**: because `E`, `succ`, and `cost` depend only on `g : D → BitVec 256`, `ex_prod` + `Fintype.expect_const` collapses both the LHS and RHS of `stage_succ_fail_split` on `(D → BitVec 256) × Y_aux` back to the **exact** physical `hstage0`, `hstage1`, `hstage2`, `hstage3` premises of `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` (and `fresh_hit_chain_s3`). Zero lines of `FreshConcrete2752`, `Fresh2752`, or `Chain2752` change.
3. **100% reuse of existing audited `8e9ad14dcf` machinery**: reuses `ordinalCoupleEquiv` (`Cylinder2752`), `fair_embedOwnerTape` (`OwnerCouple2752`), `expect_resTree_density_le` & `levels_root_step_le` (`HTCouple2752`), `CallsDegrees.expanded_loss` (`Uniform2754CallsDegrees`), and polymorphic `stage_succ_fail_split` / `hbad_of_four_defects` / `hfail_{01,23}_of_five_defects` (`Stages2752` & `StageBounds2752`).
4. **Shared directly with termination & completeness (`CERT.8.2` / `CERT.3.2.K`)**: the first-hitting post-scan `StageTimes` (`tScan = cutTime i + 13` after `0x1268`, `FreshStageStops2752.md`) and `OwnerEntry.carry` (`0x18f0`, `SignLogCapChildOwnerEntry2752`) are the exact same machine entry boundaries already proved in the capped signer walk.

### 1.2 Open Obligations Sized to ~1-Day Lean Leaves

| Leaf ID | Module & Theorem | Statement & Role | Premises | Est. Size / Kernel Time |
| :--- | :--- | :--- | :--- | :--- |
| **`CERT.3.2.6.C.1`** | `SignLogCapMomentJointStages2752` `.hstage0123_of_joint_coupling` | Prove `stage_joint_succ_fail_split` on `(D → Ans) × Y_aux`, `fair_embedExpandedOwner` (`Fair` on `Expanded Node Ans w`), per-cylinder local-carry `owner_joint_cylinder_le` (`carry : α → Fin 54398` priced via `owner_ideal_bound` before summing), and double-tip scratch `ht_joint_cylinder_le` (`TreeSite sh` scratch first-hash factor integrated out with `0` extra residue-density exponent), yielding physical `hstage0..3`. | `CERT.3.2.6.1–4`, `CERT.3.2.6.H/B/F` (`8e9ad14dcf`) | `0.5 d`; `5,000–8,000 B` raw; `2–5 kernel s` Estimated |
| **`CERT.3.2.6.C.2`** | `SignLogCapMomentStagePartitions2752` `.fresh_stage_post_setup_cylinders` | Define first-hitting `StageTimes` (`tScan = cutTime i + 13` post-`0x1268`, `tHT2..tOwn` per `FreshStageStops2752.md`), prove `hscan_in_tScan` & `hstop` (`hstop_of_collapsed_times`), and partition each nonempty stage fiber `E_s` into disjoint post-setup coordinate cylinders `(S_pre a, v_pre a)` with constant post-setup machine state and carry `carry a < newCT s` at `0x18f0`. | `CERT.3.2.K`, `CERT.3.2.CH`, `CERT.3.2.6.S`, `SignLogCapChildOwnerEntry2752` | `1.0 d`; `6,500–10,500 B` raw; `3–7 kernel s` Estimated |
| **`CERT.3.2.6.C.3`** | `SignLogCapMomentJointDefects2752` `.joint_bad_and_fail_bounds` | Define `GoodJoint_s` on the coupled uniform outputs (`Expanded Node Ans w` for `s = 0`; `(TreeSite sh → Ans) × (Fin O_s → Ans)` for `s = 1,2,3`) and discharge `hbad` and `hfail` on `(D → Ans) × Y_aux` via `CallsDegrees.expanded_loss`, `owner_loss_allowance_le`, `ht{0,1,2}_loss_allowance_le`, `Trees.charge_bound`, bucket/veto/offer-miss bounds, and `hbad_of_four_defects` / `hfail_{01,23}_of_five_defects`. | `CERT.3.2.6.C.1`, `CERT.3.2.6.B`, `CERT.3.2.6.F`, `Uniform2754CallsDegrees`, `Uniform2752Trees` | `0.75 d`; `6,000–9,500 B` raw; `3–8 kernel s` Estimated |
| **`CERT.3.2.6.C.4`** | `SignLogCapMomentHTSchedule2752` `.ht012_causal_schedule_dom` | Construct causal `stepReq` for `HT0` (`wt = 1`) and `HT1`/`HT2` (`wt = 2`, first hash -> scratch `TreeSite sh`, second hash -> output `TreeSite sh`, root offers -> `Fin O_s`), and prove by ordered bucket-cursor induction (`⌈k/2⌉, ⌊k/2⌋` child prefixes, stopping before duplicate unread/target or cap overflow) that `succ_s ∧ GoodJoint_s` implies `cost ≤ setup_s + t_star + WShape wt sh ... t_star`, while `¬ succ_s` triggers the 5-defect cover. | `CERT.3.2.6.C.1–3`, `SignLogCapHT2Exit2752` / lower-HT walk | `1.0 d`; `8,000–12,500 B` raw; `4–10 kernel s` Estimated |
| **`CERT.3.2.6.C.5`** | `SignLogCapMomentOwnerSchedule2752` `.owner_causal_schedule_dom` | Construct causal `stepReq` for Owner (`OwnerSite w ⊕ Half w ⊕ Quarter w`, cold unary degrees `7..1` -> `Half/Quarter`, degree `0` -> `ShpSite`, root callbacks -> `Fin 722181`, private joins taking alternating `min {u : ⌊u²/4⌋ ≥ T}` prefix of weight `8`), proving on `succ0 ∧ GoodJoint0` that `Goodn` holds via `¬ flawed` and `costOwn ≤ ownerFixedBlocks w + 97 + needed ...` via `Calls.billed_work`, while `¬ succ0` triggers the 5-defect cover. | `CERT.3.2.6.C.1–3`, `Uniform2754CallsOffers`, `CERT.8.2` owner walk | `1.0 d`; `8,000–12,500 B` raw; `4–10 kernel s` Estimated |
| **Total (`CERT.3.2.6.C`)** | `5` leaves (+ assembly `hcouple_4stages` / `hfresh_w` instantiation) | Closes `CERT.3.2.6.C` with `0` changes to certified `502029` / `sheet15` constants | — | **`+33,500 to +53,000 B` raw (`+16 to +40 kernel s`, `≤ 1.2 GiB`/child) Estimated** |

---

## 2. Stage 2 — Truth & Confidence Assessment for Non-Plumbing Items

| Non-Plumbing Claim | Verdict | Confidence | Basis |
| :--- | :--- | :---: | :--- |
| **1. Enlarged joint-product expectation split (`stage_joint_succ_fail_split`)** recovers the unchanged physical `hstage0..3` bounds while allowing `GoodJoint` to depend on `(ω₀, spare)` | **TRUE** | **100%** (Proved on paper & verified by exact finite enumeration in `ConcreteStageCoupling2752.py`) | Pure Fubini / `ex_prod` + `Fintype.expect_const` on finite nonempty uniform spaces; completely eliminates `astra-w17`'s quarter-site-11 unused-slot quantifier inversion without `#A ≤ #U`. |
| **2. Exact uniformity (`b = 1`) of `embedExpandedOwner`** on `Expanded Node Ans w` and **zero extra residue-density factor** from double-tip scratch slots in `HT1`/`HT2` | **TRUE** | **100%** (Measured / exact bijection & marginal identity) | `ordinalCoupleEquiv` is a permutation on `(Unread → Ans) × (I_full → Ans)`; `fair_embedOwnerTape` (`8e9ad14dcf`) handles `Tape Node Ans w` while `(Half w → Ans) × (Quarter w → Ans)` is the identity on disjoint coordinates; in `HT1`/`HT2`, `WShape` is independent of `ω_scratch`, so `𝔼_{ω_scratch}[1] = 1` leaves `G ≤ 1023 · 21976 = 22,481,448` unchanged. |
| **3. Defect budgets `stageLoss 0..3`, `stageBadQ 0..3`, `stageFailQ 0..1`, `stageBadQ 2..3 + stageVetoQ 2..3`** absorb `flawed` (incl. `7` intermediate unary degrees), single-list low-119 repeat pairs, bucket overflow, 14-veto, and old/enlarged offer exhaustion | **TRUE** | **100%** (Measured from `src/Uniform2752SignSheet15.lean` & `ConcreteStageCoupling2752.py`) | Verified in exact rational arithmetic: Owner `39/2^36 + max_w repeatPairsOwner(w)/2^119` leaves **`99.98%`** spare inside the `2^-79` secondary term of `stageLoss 0`; HT0/1/2 `2^-33/38/44 + repeatPairsHT/2^119` leaves **`98.32%–99.05%`** spare inside `2^-85/86`; all 4 `stageBadQ` and `stageFailQ` sums pass `stage_surcharge_ok`. |
| **4. Disjointness of fresh stage search packets from `S_pre` (keygen + earlier scans + earlier stages + current WOTS/ring setup)** up to the first low-119 repeat / collision stop | **TRUE** | **98%** (High; requires checking packet domain separation in Lean) | Keygen reads only HT3 tree packets; scan queries have distinct salt indices; lower-HT and Owner packets carry the current attempt's fresh 120-bit/128-bit digest/salt prefix and `(row, site, degree, nonce)` tags (`SignLogCapChildNamedRing2752.serialNo`, `Calls.Wire.regions`). Any collision on the low 119/120 bits with an earlier query or within the stage is stopped *before* the duplicate request and charged to `RepeatLow119` / `flawed`. |
| **5. Physical RISC-V traversal order vs `WShape` (`reach`) and `needed` (`scanTrace` + `tries`)** on joint-good outcomes (`CERT.3.2.6.C.4–5`) | **TRUE** | **96%** (Main Lean engineering care item) | As `StageJointProduct2752.md` notes, `tries` and `WShape` depend on **ordered** child discovery (`⌈k/2⌉, ⌊k/2⌋` alternating draws and within-bucket cursor order), not merely unordered candidate sets. Both the installed HT merge loop and the Owner merge loop (`WalkLive` / `Uniform2754CallsScan.scan_eq`) advance alternating child cursors and suspend immediately upon filling demand `T`, matching `reach` and `tauH`. At private levels (`row 0, 1`), all pairs match (`m = 1`), consuming `min {u : ⌊u²/4⌋ ≥ T}` distinct child slots at `8` blocks per cold fill (`0` on hot reuse). |

---

## 3. Stage 3 — Worked Mathematical Arguments

### 3.1 Enlarged Joint-Product Split (`stage_joint_succ_fail_split`, Zero Outer Interface Change)

Let $X_0 := (D \to \text{BitVec } 256)$ and let $Y$ be any finite nonempty auxiliary type (`[Fintype Y] [Nonempty Y]`). For any $E, \text{succ} : X_0 \to \text{Prop}$, $\text{cost} : X_0 \to \mathbb{N}$, and **joint** good predicate $\text{GoodJoint} : X_0 \times Y \to \text{Prop}$, define on $X := X_0 \times Y$:
$$\tilde{E}(g, y) := E(g), \qquad \widetilde{\text{succ}}(g, y) := \text{succ}(g), \qquad \widetilde{\text{cost}}(g, y) := \text{cost}(g).$$

**Theorem 3.1 (`stage_joint_succ_fail_split`).** *Assume $0 \le Y_{\text{succ}}, Y_{\text{fail}}, \text{hardBound}$ and:*
1. *(Joint good-success moment)* $\mathbb{E}_{(g, y) \in X_0 \times Y}[\mathbf{1}_{E(g) \land \text{succ}(g) \land \text{GoodJoint}(g, y)} R^{\text{cost}(g)}] \le \text{ordBound} \cdot \mathbb{E}_{g \in X_0}[\mathbf{1}_{E(g)}]$;
2. *(Pointwise hard cap)* $\forall g \in X_0,\; E(g) \implies R^{\text{cost}(g)} \le \text{hardBound}$;
3. *(Joint bad-success mass)* $\mathbb{E}_{(g, y) \in X_0 \times Y}[\mathbf{1}_{E(g) \land \text{succ}(g) \land \neg\text{GoodJoint}(g, y)}] \le \text{badCap} \cdot \mathbb{E}_{g \in X_0}[\mathbf{1}_{E(g)}]$;
4. *(Joint or physical failure mass)* $\mathbb{E}_{(g, y) \in X_0 \times Y}[\mathbf{1}_{E(g) \land \neg\text{succ}(g)}] \le \text{failCap} \cdot \mathbb{E}_{g \in X_0}[\mathbf{1}_{E(g)}]$.

*Then the unchanged physical expectation satisfies:*
$$\mathbb{E}_{g \in X_0}\!\left[\mathbf{1}_{E(g)} R^{\text{cost}(g)} \begin{cases} Y_{\text{succ}} & \text{if } \text{succ}(g) \\ Y_{\text{fail}} & \text{if } \neg\text{succ}(g) \end{cases}\right] \;\le\; \bigl((\text{ordBound} + \text{hardBound} \cdot \text{badCap}) Y_{\text{succ}} + (\text{hardBound} \cdot \text{failCap}) Y_{\text{fail}}\bigr) \cdot \mathbb{E}_{g \in X_0}[\mathbf{1}_{E(g)}].$$

*Proof.* For any $F : X_0 \to \mathbb{R}$, since $Y$ is finite and nonempty, `ex_prod` and `Fintype.expect_const` give
$$\mathbb{E}_{(g, y) \in X_0 \times Y}[F(g)] = \mathbb{E}_{g \in X_0}\!\left[\mathbb{E}_{y \in Y}[F(g)]\right] = \mathbb{E}_{g \in X_0}[F(g)].$$
Applying this identity to $F(g) := \mathbf{1}_{E(g)}$ rewrites $\mathbb{E}_{g \in X_0}[\mathbf{1}_{E(g)}]$ as $\mathbb{E}_{(g, y) \in X}[\mathbf{1}_{\tilde{E}(g, y)}]$ in hypotheses (1), (3), (4) and on the RHS, and applying it to the stage integrand rewrites the LHS as $\mathbb{E}_{p \in X}[\mathbf{1}_{\tilde{E}(p)} R^{\widetilde{\text{cost}}(p)} \text{ite}(\widetilde{\text{succ}}(p), Y_{\text{succ}}, Y_{\text{fail}})]$. Applying `stage_succ_fail_split` (`SignLogCapMomentStages2752.lean`) on $X = X_0 \times Y$ finishes immediately. $\square$

*(Remark: Even `hfail` in (4) benefits from living on $X_0 \times Y$! To prove $\mathbb{E}_{g}[\mathbf{1}_{E(g) \land \neg\text{succ}(g)}] = \mathbb{E}_{(g, y)}[\mathbf{1}_{E(g) \land \neg\text{succ}(g)}] \le \text{failCap} \cdot \mathbb{E}_{g}[\mathbf{1}_{E(g)}]$, we apply `hfail_01_of_five_defects` or `hfail_23_of_five_defects` on $X = X_0 \times Y$, where the 5 defect events $D_{\text{loss}}, D_{\text{bkt}}, D_{\text{veto}}, D_{\text{miss}}, D_{\text{refusal/extra}}$ ARE allowed to inspect the coupled uniform array $(\tilde{\omega}, \text{spare})$!)*

---

### 3.2 Owner Expanded Joint Coupling & Local Carry (`s = 0`, Resolving Quarter Site 11)

Fix width $w \in \{w_{16}, w_{32}, w_{64}\}$. Using `CallsDegrees.Half w = Band (2 * w.owners) (halves w)` and `CallsDegrees.Quarter w = Band (4 * w.owners) 5` (`src/Uniform2754CallsDegrees.lean:36-47`), define the full Owner ordinal-and-intermediate target index type and auxiliary product space:
$$\text{OwnerFullSite}(w) := \text{OwnerSite } w \oplus \text{Half } w \oplus \text{Quarter } w, \qquad Y_{\text{own}}(w) := (\text{OwnerFullSite } w \to \text{Ans}) \times \text{Tape Node Ans } w.$$
Exact target cardinalities (`#OwnerFullSite(w)`, verified in `ConcreteStageCoupling2752.py` from `wholeCacheSpec`):
- `w16`: `#OwnerSite = 777,417` (`55,236` below-root + `722,181` root offers), `#Half = 5,600` (`32 * 7 * 25`), `#Quarter = 2,240` (`64 * 7 * 5`) $\implies$ **`#OwnerFullSite(w16) = 785,257`**;
- `w32`: `#OwnerSite = 779,241` (`57,060` + `722,181`), `#Half = 7,616` (`64 * 7 * 17`), `#Quarter = 4,480` (`128 * 7 * 5`) $\implies$ **`#OwnerFullSite(w32) = 791,337`**;
- `w64`: `#OwnerSite = 787,081` (`64,900` + `722,181`), `#Half = 13,440` (`128 * 7 * 15`), `#Quarter = 8,960` (`256 * 7 * 5`) $\implies$ **`#OwnerFullSite(w64) = 809,481`**.

Define the deterministic expanded embedding
$$\text{embedExpandedOwner}(w) : Y_{\text{own}}(w) \to \text{Expanded Node Ans } w$$
by
$$\text{embedExpandedOwner}(w)(\tilde{\omega}, \text{spare}) := \Bigl(\text{embedOwnerTape } w\; (\tilde{\omega} \circ \text{inl},\, \text{spare}),\; (\tilde{\omega} \circ \text{inr} \circ \text{inl},\, \tilde{\omega} \circ \text{inr} \circ \text{inr})\Bigr).$$

**Lemma 3.2 (`fair_embedExpandedOwner`).** *For every $w \in \{w_{16}, w_{32}, w_{64}\}$, `embedExpandedOwner w` is `Fair` (exact uniform marginal, $b = 1$) on `Expanded Node Ans w`.*

*Proof.* Under the canonical product decomposition $(\text{OwnerFullSite } w \to \text{Ans}) \simeq (\text{OwnerSite } w \to \text{Ans}) \times (\text{Half } w \to \text{Ans}) \times (\text{Quarter } w \to \text{Ans})$, the first component $(\omega_{\text{ord}}, \text{spare}) \mapsto \text{embedOwnerTape } w\; (\omega_{\text{ord}}, \text{spare})$ is `Fair` by `fair_embedOwnerTape w` (`SignLogCapMomentOwnerCouple2752.lean:190`), and the second component is the identity `Fair` map on $(\text{Half } w \to \text{Ans}) \times (\text{Quarter } w \to \text{Ans})$. Combining by `Fair.prod` and `ex_equiv` yields `Fair (embedExpandedOwner w)`. $\square$

**Theorem 3.3 (Per-Cylinder Local-Carry Owner Coupling & Resolution of Quarter Site 11).** *Partition the stage-0 entry fiber $E_0'$ into disjoint post-setup coordinate cylinders $\{\text{Cyl}(S_{\text{pre}}(a), v_{\text{pre}}(a))\}_{a \in \alpha}$, where each cylinder $a \in \alpha$ has fixed incoming carry $c(a) < \text{newCT } 0 = 54398$ (read from memory `0x18f0` at `tEntry`, `OwnerEntry.carry`) and a $T_a$-step causal schedule*
$$\text{stepReq}_a : \mathbb{N} \to \text{List Ans} \to \text{Option}\bigl(\text{Unread}(S_{\text{pre}}(a)) \times \text{OwnerFullSite}(w)\bigr).$$
*For $(z_0, \tilde{\omega}_0, \text{spare}) \in (\text{Unread}(S_{\text{pre}}(a)) \to \text{Ans}) \times Y_{\text{own}}(w)$, let $g := \text{mergeCyl}(S_{\text{pre}}(a), v_{\text{pre}}(a), z_0)$, $(z, \tilde{\omega}) := \text{ordinalCouple}(\text{stepReq}_a, T_a, (z_0, \tilde{\omega}_0))$, $\text{exp\_tp} := \text{embedExpandedOwner } w\; (\tilde{\omega}, \text{spare})$, and $\text{acc}_a := \text{accept } 0\; c(a)\; \text{Screened}$. Assume that whenever $\text{succ}_0(g)$ and $\text{GoodJoint}_0(a, z_0, \tilde{\omega}_0, \text{spare})$ hold:*
1. $\neg\texttt{flawed}(\texttt{merkleNodeOf}, \texttt{rsd}, \text{exp\_tp})$ *(which immediately entails $\texttt{Goodn}\;\texttt{merkleNodeOf}\;\texttt{rsd}\;(\text{shape } w)\;\text{exp\_tp}.1.1$!)*, and
2. $\text{costOwn}(g) \le (\text{ownerFixedBlocks } w + 97) + \texttt{needed}\;\texttt{merkleNodeOf}\;\texttt{rsd}\;\text{acc}_a\;\text{exp\_tp}.1$.

*Then, summing across all $a \in \alpha$ with **different** carries $c(a) < 54398$:*
$$\mathbb{E}_{(g, y) \in X_0 \times Y_{\text{own}}(w)}\!\left[\mathbf{1}_{E_0'(g) \land \text{succ}_0(g) \land \text{GoodJoint}_0(g, y)} R^{\text{costOwn}(g)}\right] \;\le\; \left(zWidth(w) \cdot \frac{\text{CountScreen.data}[0].\text{multiplier}}{10^{10}}\right) \cdot \mathbb{E}_{g \in X_0}[\mathbf{1}_{E_0'(g)}].$$

*Proof.* On each cylinder $a \in \alpha$, factor $g = \text{mergeCyl}(S_{\text{pre}}(a), v_{\text{pre}}(a), z_0)$ via `expect_cyl_factor`. On $(\text{Unread}(S_{\text{pre}}(a)) \to \text{Ans}) \times (\text{OwnerFullSite}(w) \to \text{Ans})$, `ordinalCoupleEquiv` is a measure-preserving bijection sending $(z_0, \tilde{\omega}_0) \mapsto (z, \tilde{\omega})$. On the event $\text{succ}_0(g) \land \text{GoodJoint}_0$, conditions (1)–(2) and $R \ge 1$ bound $R^{\text{costOwn}(g)}$ pointwise by
$$R^{\text{ownerFixedBlocks } w + 97} \cdot \mathbf{1}_{\texttt{Goodn}(\text{exp\_tp}.1.1)} R^{\texttt{needed}(\text{acc}_a, \text{exp\_tp}.1)}.$$
Dropping the remaining indicator $\text{succ}_0 \land \text{GoodJoint}_0$ (since the RHS is nonnegative), averaging $(z, \tilde{\omega}, \text{spare})$ first over $z$ (`Fintype.expect_const`) and then over $(\tilde{\omega}, \text{spare})$ via Lemma 3.2 (`fair_embedExpandedOwner`) yields exactly
$$R^{\text{ownerFixedBlocks } w + 97} \cdot \texttt{Weighted.offered}\;\texttt{merkleNodeOf}\;\texttt{rsd}\;\texttt{ftsWeight}\;\text{acc}_a\; R\; (\text{shape } w)\; (\text{limits } w).\text{length}.$$
Now apply `owner_ideal_bound w` (`SignLogCapMomentOwnerPrice2752.lean:62`) at $\text{acc}_a$ using `owner_bal_rsd` and `owner_accept_mean (hc := c(a) < 54398)`: this bounds that cylinder's factor by $zWidth(w) \cdot \text{data}[0].\text{multiplier} / 10^{10}$, which is **independent of $c(a)$**! Multiplying by $\mathbb{E}_g[\mathbf{1}_{\text{Cyl}_a(g)}]$ and summing over disjoint cylinders $a \in \alpha$ gives the theorem. $\square$

**How Quarter Site 11 (`OwnerStageUnusedSlots2752.md`) Works Here**:
At scan `57,661` / col `410`, quarter site `11` issues `3` chains (`nonces 0, 1, 2`), so `stepReq_a` swaps the `3 * 7 = 21` intermediate calls into `Quarter w` indices `(11, d, 0..2)` (`d = 7..1`) and the `3` degree-`0` calls into `OwnerSite w` tip ordinals `(11, 0..2)`, leaving tip ordinals `(11, 3)` and `(11, 4)` untouched at $\tilde{\omega}_0(11, 3), \tilde{\omega}_0(11, 4)$.
- For the $1 - O(2^{-128})$ fraction of $(\tilde{\omega}_0, \text{spare})$ where $\neg\texttt{flawed}(\text{exp\_tp})$ holds, `(11, 0..4)` have 5 distinct `merkleNodeOf` values, `Goodn` holds on `exp_tp.1.1`, `lst` at quarter site `11` has prefix `[node(0), node(1), node(2)]` matching the 3 physical chains, and `billed_work` bounds the physical work by `needed`.
- For the $\le 2^{-129}$ fraction of $\tilde{\omega}_0$ where $\tilde{\omega}_0(11, 3)$ and $\tilde{\omega}_0(11, 4)$ collide (or collide with `0..2`), `flawed exp_tp` holds, so $(z_0, \tilde{\omega}_0, \text{spare}) \notin \text{GoodJoint}_0$, and its mass is accounted for on the uniform marginal `exp_tp` inside $\Pr[\texttt{flawed}(\text{exp\_tp})] \le \texttt{Shortage.bill}(w.\text{owners}) \le 39 / 2^{36} < \texttt{stageLoss } 0$!

---

### 3.3 Lower-HT Double-Tip Scratch & Joint Coupling (`s ∈ {1, 2, 3}`, `HT0, HT1, HT2`)

For $s \in \{1, 2, 3\}$ (`sh_1 = ht0`, `sh_2 = ht1`, `sh_3 = ht2`; offer caps $O_1 = 898{,}520$, $O_2 = 1{,}090{,}041$, $O_3 = 1{,}328{,}199$; tip weights $wt_1 = 1$, $wt_2 = wt_3 = 2$), define the enlarged target index type:
$$\tilde{I}_{\text{HT}}(s) := \begin{cases}
\text{TreeSite } \text{ht0} \oplus \text{Fin } 898520, & s = 1 \text{ (single-hash tips, } wt_1 = 1\text{)}, \\
\text{TreeSite } sh_s \oplus \text{TreeSite } sh_s \oplus \text{Fin } O_s, & s \in \{2, 3\} \text{ (double-hash tips, } wt_s = 2\text{)}.
\end{cases}$$
Exact coordinate counts (`#\tilde{I}_{HT}(s)` and `resCoords`, verified in `ConcreteStageCoupling2752.py` directly from `src/Uniform2752Trees.lean`):
- `HT0` (`s = 1`): `#TreeSite(ht0) = 99,502` (`4,096` leaf slots + `95,406` internal `resCoords`), `#Offers = 898,520` $\implies$ **`#\tilde{I}_{HT}(1) = 998,022`**;
- `HT1` (`s = 2`): `#TreeSite(ht1) = 104,496` (`2,976` leaf slots + `101,520` internal `resCoords`), `#LeafScratch = 2,976`, `#Offers = 1,090,041` $\implies$ **`#\tilde{I}_{HT}(2) = 1,197,513`** with `LeafSite(ht1)` scratch (or `1,299,033` with full `TreeSite(ht1)` scratch);
- `HT2` (`s = 3`): `#TreeSite(ht2) = 105,160` (`4,096` leaf slots + `101,064` internal `resCoords`), `#LeafScratch = 4,096`, `#Offers = 1,328,199` $\implies$ **`#\tilde{I}_{HT}(3) = 1,437,455`** (or `1,538,519` with full `TreeSite(ht2)` scratch).
All three `resCoords` values (`95,406`, `101,520`, `101,064`) lie strictly below `1023 * 21976 = 22,481,448`.

**Lemma 3.4 (Zero Extra Residue-Density Cost for Double-Tip First-Hash Scratch Slots).** *On each post-setup cylinder $a \in \alpha$ of stage $s \in \{2, 3\}$, let $(z, (\omega_{\text{scratch}}, \omega_{\text{tree}}, \omega_{\text{off}})) := \text{ordinalCouple}(\text{stepReq}_a, T_a, (z_0, \tilde{\omega}_0))$. Because $t_\star = \text{tries}(\text{acc}_a, \omega_{\text{off}}, \text{finRange } O_s)$ and $\text{WShape } 2\; sh_s\; (\text{resTreeOf } sh_s\; \omega_{\text{tree}})\; t_\star$ do not depend on $(z, \omega_{\text{scratch}})$, integrating out $(z, \omega_{\text{scratch}})$ multiplies by $1$ (`Fintype.expect_const`), leaving the residue-density factor at*
$$\bigl(1 + 2^{-110}\bigr)^{\text{resCoords}(sh_s)} \le \bigl(1 + 2^{-110}\bigr)^{1023 \cdot 21976} = \text{htResidueDensity}.$$

*Proof.* By `ordinalCoupleEquiv`, $(z, \omega_{\text{scratch}}, \omega_{\text{tree}}, \omega_{\text{off}})$ is uniform on the four-way product space. On $\text{succ}_s(g) \land \text{GoodJoint}_s(a, z_0, \tilde{\omega}_0)$, $R^{\text{cost}(g)} \le R^{\text{setup}_s + t_\star + \text{WShape } 2\; sh_s\; (\text{resTreeOf } sh_s\; \omega_{\text{tree}})\; t_\star}$. Dropping the indicator, averaging over $(z, \omega_{\text{scratch}})$ is constant, and averaging over $(\omega_{\text{tree}}, \omega_{\text{off}})$ applies `ex_tries`, `expect_resTree_density_le`, and `levels_root_step_le` verbatim as in `SignLogCapMomentHTCouple2752.ht_cylinder_couple_le`. $\square$

---

### 3.4 Exact Defect-Allowance Slack Table (`src/Uniform2752SignSheet15.lean`, Measured)

Verified in exact rational arithmetic by `docs/reduction/scripts/ConcreteStageCoupling2752.py`:

| Stage `s` | Primary Shortage Bound | Max Single-List Repeat Pairs `/ 2^119` | Combined Loss vs `stageLoss s` | Secondary-Term Spare Fraction | `stageBadQ s` Margin (`stageBadQ - sum4`) |
| :--- | :--- | :--- | :--- | ---: | ---: |
| `0` (Owner) | `39 / 2^36` (`expanded_loss`) | `173,341,810 / 2^119` (`w16` max) | `≤ 39/2^36 + 1/2^79` | **`99.98%`** of `2^-79` spare | `+6.246e-07` (`32.7%` of `2^-19`) |
| `1` (HT0) | `1 / 2^33` (`Trees.charge_bound`) | `162,392,136 / 2^119` | `≤ 1/2^33 + 1/2^85` | **`99.05%`** of `2^-85` spare | `+3.479e-09` (`2.92%` of `2^-23`) |
| `2` (HT1) | `1 / 2^38` (`Trees.charge_bound`) | `108,604,602 / 2^119` | `≤ 1/2^38 + 1/2^86` | **`98.74%`** of `2^-86` spare | `+9.865e-11` (`2.65%` of `2^-28`) |
| `3` (HT2) | `1 / 2^44` (`Trees.charge_bound`) | `144,008,104 / 2^119` | `≤ 1/2^44 + 1/2^86` | **`98.32%`** of `2^-86` spare | `+1.418e-12` (`2.44%` of `2^-34`) |
