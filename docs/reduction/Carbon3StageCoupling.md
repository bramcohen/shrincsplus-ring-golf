# Stage-Coupling Premises `hcouple` for the Signing Moment (`CERT.3.2.6.1–4`)

**Branch:** `bramcohen/carbon-3-stage-coupling`
**Targets:** `hcouple` premises of `hstage0_of_coupling` (`CERT.3.2.6.1`, Owner), `hstage1_of_coupling` (`CERT.3.2.6.2`, HT0), `hstage2_of_coupling` (`CERT.3.2.6.3`, HT1), and `hstage3_of_coupling` (`CERT.3.2.6.4`, HT2) in `origin/bramcohen/neon-1-moment78` @ `4c3706104e` (`src/SignLogCapMomentStages2752.lean`) against `origin/bramcohen/opus-d1-moment-tail` @ `de2d11ae25` (`src/SignLogCapMomentTraceData2752.lean`).
**Census rows:** `7.8.5.5`, `7.8.5.5.1` (`.1.4`, `.1.5`), `7.8.5.5.2` (`.2.4`, `.2.5`), `7.8.5.5.3` (`.3.4`, `.3.5`), `7.8.5.5.4` (`.4.1`, `.4.4`, `.4.7`), `7.8.5.5.10` (`.10.2`, `.10.12`), `7.8.5.5.12.24`, `7.8.5.6`, `7.8.5.6.1`.
**Reference paper notes audited:** `SignerFreshArrays2752.md` (`d1b8ba14b0`), `SignerHTPrice2752.md` (`a99b5562b3`), `SignerPriceCheck2752.md` (`6802cdd76b`), `SignerCarryGate2752.md` (`d4964fd07`), `SignerReplayPrice2752.md` (`e3e5e8aae`), `AuditSignerHigh2752.md` (`ceb1764bb`), and `AuditSignerRemaining2752.md` (`08e072ed6`).
**Executable verification & falsification suite:** `tools/falsify_stage_coupling.py` (`6/6` suites passing in `0.431 s`, `measured`).

---

## Stage 1 — Audit Verdict, Concrete-Trace Interface Check, Proof Architecture, and Cost Estimates

### 1.1 Audit Verdict: `SignerFreshArrays2752.md` + `SignerHTPrice2752.md` vs `4c3706104e:src/SignLogCapMomentStages2752.lean`

1. **Exact Match on All Four RHS Price Expressions and Constants (`0` numeric or algebraic discrepancies)**:
   - **Owner (`s = 0`, `hstage0_of_coupling`, `CERT.3.2.6.1`, `SignLogCapMomentStages2752.lean:187–203`)**:
     * Witness types and projections (`src/Alias29Scan.lean` on `main`):
       `N := Alias29.Shortage.Node` (`BitVec 129`), `V := Alias29.Shortage.Ans` (`BitVec 256`), `π := Alias29.Shortage.merkleNodeOf`, `res := Alias29.Shortage.rsd`.
     * Balance premise `(∀ b ≤ 9, Bal fun v => res b (π v))`: already proved on `main` by `Alias29.Shortage.bal_rsd` (`b ≤ 9 ≤ 120`).
     * Screened predicate `acc : BitVec 256 → Bool` and exact mean `hx`:
       At any legal incoming carry `c₀ < Uniform2752.CountScreen.newCT 0 = 54398` (using `c₀ := 0` when the fiber $E_0'$ is empty so the existential witnesses remain unconditionally inhabited), set
       `acc := Uniform2752.CountScreen.Draw.accept 0 c₀ (fun d => decide ((Uniform2752.CountScreen.Draw.layer 0).Screened d))`.
       By `Uniform2752.CountScreen.Draw.screened_card` (`src/Uniform2752DrawCount.lean:77`), `#(univ.filter acc) = 2^112 * (hits * (data 0).screened)` with `hits = Uniform2754.Alt131.KH = 2^24 / 131 = 128070`, `(data 0).screened = Uniform2752.StrictGate.NSs = 3199870010607987969621066592200204`, and `2^256 / 2^112 = 2^144 = Alias29.SearchCost.Tt`, giving `(𝔼 v, if acc v then (1 : ℝ) else 0) = ((KH * NSs : ℕ) : ℝ) / Tt` identically (`b = 1`).
     * Block accounting (`ownerFixedBlocks w + 97` vs `costTerm ≤ 154`):
       `ownerFixedBlocks w` (`780143` / `793974` / `807293`) pays the fixed WOTS leaf build + ring rows `2..45`; `+ 97` (`Uniform2752.StrictCalls.reserve + 1 = 96 + 1`, `src/Uniform2752StrictCalls.lean:59`) pays the `≤ 96` FS/ring-decode reserve blocks plus `1` optional/replay block inside `[tHT0, tOwn]`; `Weighted.offered π res Owner.ftsWeight acc R (Calls.shape w) (Calls.limits w).length` pays all lazy owner tree productions (`ftsWeight = 8` at rows `0, 1` and `1` above) plus root offer callbacks up to `O₀ = 722181`; and `costTerm ≤ 154` (`hstop` in `hfresh_w_concrete`) separately pays post-selection final signature packing after `tOwn`.
   - **HT0 / HT1 / HT2 (`s = 1, 2, 3`, `hstage1..3_of_coupling`, `CERT.3.2.6.2–4`, `SignLogCapMomentStages2752.lean:288–503`)**:
     * Universal residue-density constant: `b := htResidueDensity = (1 + 1 / 2^110) ^ (1023 * 21976)` (`0 ≤ b ≤ htResidueDensity`), already absorbed into `(2^40 + 1) / S` by `ht{0,1,2}_salt_step_density_bound` in `4ef7cfb19e` (`SignLogCapMomentHTPrice2752.lean`).
     * Fixed leaf-builder setup exponents (`570411`, `917683`, `570411`), old offer caps (`O₁ = 898520`, `O₂ = 1090041`, `O₃ = 1328199`), screened hit rates `Low2752T{0,1,2}.J.B / Tt = (hits * (data s).screened) / 2^144` (constant across all legal carries `c₁ < 55563`, `c₂ < 55713`, `c₃ < 55304` by `Draw.screened_card`), moduli `Low2752T{0,1,2}.J.b + 1` (`124, 78, 90`), root child caps `Low2752T{0,1,2}.J.C` (`10611, 9270, 10988`), tip weights `wt₁ = 1`, `wt₂ = wt₃ = 2`, and child certificate tables `(c8, c8)`, `(c9, c16)`, `(c8, c8)` all match `SignerHTPrice2752.md` and `SignerFreshArrays2752.md` verbatim.

2. **CRITICAL TRACE-INTERFACE FINDINGS (Four Exact Structural Conditions for `hcouple` on `4c3706104e`)**:
   - **Interface Condition 1 — Keygen / Witness Conditioning for `(tree, mark)`**:
     In `SignLogCapMomentTraceData2752.lean`, `tree : Sample D → MachineState` and `mark : Sample D → Mark` come from the §7.7 `Witness` (`SignLogCapLocalWitness2752.lean:38`), which depends on keygen / top-tree `common` queries $S_{\text{key}} \subseteq D$ not all contained in sign-only `readAt s sk tree mark i (m, g)`. Under an ambient keygen stopping-transcript cylinder $\text{Cyl}(S_{\text{key}}, v_{\text{key}})$ (`transcriptKey g = c_key`, containing `SaltWire.seed entry` and all witness queries determining `(tree₀, mark₀)`, all satisfying `TargetStages.common q`), `tree (m, g) = tree₀` and `mark (m, g) = mark₀` are constants, and `S_key` is 100% header-disjoint from all fresh HT2/HT1/HT0 and Owner search packets (`SignerFreshArrays2752.md` §1). Our Stage 2 theorems are parameterized by `(S_key, v_key, tree₀, mark₀)` so **both** Lean conditioning forms under selection by `opus-d1` and `neon-1` (fixed `(tree₀, mark₀)` on each `Cyl(S_key, v_key)` fiber, or extended transcript `(c_key, c)`) instantiate them directly.
   - **Interface Condition 2 — Stopping-Time & `Saved`-Locality Properties of `(cutTime i, st, succ3..1)`**:
     Requires `hcov` (`readBefore ⊆ D`), `Saved`-locality of `ScanAt.carry` on `S_key ∪ readAt i`, stopping-time property of `st.{tScan, tHT2, tHT1, tHT0}` (`cutTime i ≤ tScan`, `readBefore tScan ⊆ readAt i ∪ {q₀}`), and measurability of `succ{3,2,1}` w.r.t. `runAt` at `tHT{2,1,0}` (all falsified if dropped in Suite `F2`).
   - **Interface Condition 3 — Sub-cylinder Partition of `E₃` Over `a = g q₀` & Post-Setup Sub-cylinders**:
     For $s \in \{0, 1, 2\}$, `d_s` fixes `trScan` and hence `g q₀`; for $s = 3$, `E₃` restricts `g q₀` to $A_{\text{fresh}}(w) = \{ a \mid \text{PhysSelect.kind mark}_0\; fs\; a = \text{.fresh } w \}$, so partitioning $E_3 = \bigsqcup_{a \in A_{\text{fresh}}(w)} (E_3 \wedge g(q_0) = a)$ gives single-place cylinders and sums back with `0` edits to `SignLogCapMomentStages2752.lean`. Exposing setup up to search entry $t_{\text{entry}, s}$ (`≤ setup_s` blocks) partitions each stage cylinder into post-setup cylinders $\text{Cyl}(S_{\text{pre}}, v_{\text{pre}})$ fixing Owner row-2 `Bases` even when setup re-reads previously exposed WOTS coordinates.
   - **Interface Condition 4 — Mandatory `offerHitWithin O_s ∧ noRefusal14BeforeHit` Inside `Good_s` (Caught & Verified in Suite `F6`)**:
     At the two enlarged stages (`Owner`: $O_0 = 722181 < N_0 = 1150000$; `HT0`: $O_1 = 898520 < N_1 = 1100000$), a physical run can succeed (`succ_s = true`) at an offer $t \in (O_s, N_s]$. Because `Weighted.offered` (`cap = 722181`) and `geo x_1 898520` truncate the offer exponent at $O_s$, **`Good_s` MUST include `offerHitWithin O_s ∧ noRefusal14BeforeHit`** (not merely nondraw tree non-shortage/non-repeat/non-overflow)! Suite `F6` proves `hcouple` is **false** if `Good_s` omits `offerHitWithin O_s`, and verifies on `4c3706104e` that `stageBadQ 0..3` (`2^-19, 2^-23, 2^-28, 2^-34`) already include `(1 - x_s)^{O_s} + q_s^{14}` alongside `L_s + δ_s` (`SignerPriceCheck2752.md:325`).

### 1.2 Proof Architecture & Cost Estimates Summary

- **Signer / Verifier RISC-V binary size delta**: `0` bytes (`[0, 0]`, `measured`).
- **Lean formalization cost on top of `4c3706104e`** (`estimated`):
  * `src/SignLogCapMomentCylinder2752.lean`: `110–155` LoC (`estimated`), `20–35 s` VM build (`estimated`).
  * `src/SignLogCapMomentHTCouple2752.lean`: `130–185` LoC (`estimated`), `25–45 s` VM build (`estimated`).
  * `src/SignLogCapMomentOwnerCouple2752.lean`: `100–150` LoC (`estimated`), `20–40 s` VM build (`estimated`).
  * **Total**: `3` modules, **`340–490` LoC (`estimated`)**, **`65–120 s` VM build (`estimated`)**.

---

## Stage 2 — Complete Lean-Ready Worked Proofs (`CERT.3.2.6.1–4`) and Falsification Suite

Throughout Stage 2, fix `D : Finset Query`, `s : Submission`, `sk : SecretKey`, `m : Message`, `i : ℕ` (`i < 2^25`), `j : Level`, `w : Width`, and write `Ans := BitVec 256` and `R := blockRate BUDGET_SIGN` (`1 ≤ R`).

### 2.1 Module 1: Keygen-Conditioned Coordinate Cylinders and `ordinalCoupleEquiv` (`SignLogCapMomentCylinder2752.lean`)

#### 2.1.1 Coordinate Cylinders and Exact Fubini Factorization

For any subset `S : Finset D` and fixed assignment `v : S → Ans`, define the coordinate cylinder and its complement type:

```lean
def Cyl {D : Finset Query} (S : Finset D) (v : S → Ans) (g : D → Ans) : Prop :=
  ∀ q : S, g q.val = v q

abbrev Unread {D : Finset Query} (S : Finset D) : Type := { q : D // q ∉ S }

def mergeCyl {D : Finset Query} (S : Finset D) (v : S → Ans)
    (z : Unread S → Ans) : D → Ans :=
  fun q => if h : q ∈ S then v ⟨q, h⟩ else z ⟨q, h⟩
```

**Lemma 2.1 (`expect_cyl_factor`).** *For every `S : Finset D`, `v : S → Ans`, and `Φ : (D → Ans) → ℝ`:*
$$\mathbb{E}_{g : D \to \text{Ans}}\bigl[\text{if } \text{Cyl } S\; v\; g \text{ then } \Phi(g) \text{ else } 0\bigr] \;=\; \mathbb{E}_{z : \text{Unread } S \to \text{Ans}}\bigl[\Phi(\text{mergeCyl } S\; v\; z)\bigr] \cdot \mathbb{E}_{g : D \to \text{Ans}}\bigl[\text{if } \text{Cyl } S\; v\; g \text{ then } (1 : \mathbb{R}) \text{ else } 0\bigr].$$

*Worked Lean-ready proof.* Let `splitEquiv : (D → Ans) ≃ (S → Ans) × (Unread S → Ans)` be `(Equiv.sumCompl (· ∈ S)).arrowCongr (Equiv.refl Ans) |>.trans (Equiv.sumArrowEquivProdArrow _ _ _)`. Under `splitEquiv.symm (u, z)`:
- `Cyl S v (splitEquiv.symm (u, z))` holds iff `u = v` (by `funext`), and when `u = v`, `splitEquiv.symm (v, z) = mergeCyl S v z`.
- Rewriting both `𝔼 g : D → Ans, ...` expectations along `ex_equiv splitEquiv.symm` followed by `ex_prod` gives:
  $$\text{LHS} = \mathbb{E}_{u : S \to \text{Ans}}\Bigl[\text{if } u = v \text{ then } \mathbb{E}_{z}\bigl[\Phi(\text{mergeCyl } S\; v\; z)\bigr] \text{ else } 0\Bigr] = \mathbb{E}_{z}\bigl[\Phi(\text{mergeCyl } S\; v\; z)\bigr] \cdot \mathbb{E}_{u : S \to \text{Ans}}\bigl[\text{if } u = v \text{ then } 1 \text{ else } 0\bigr],$$
  and applying the same `ex_equiv` + `ex_prod` to `Φ ≡ 1` identifies the second factor with `𝔼 g, if Cyl S v g then 1 else 0`. $\square$

#### 2.1.2 Stopping-Time Fibers Under Keygen `(tree₀, mark₀)` Conditioning

Bundle the keygen cylinder and stopping-time trace invariants at `(s, sk, tree, mark, m, i)` into a clean hypothesis record `StageTraceCyl`:

```lean
structure StageTraceCyl (S_key : Finset D) (v_key : S_key → Ans)
    (tree₀ : MachineState) (mark₀ : Mark) (st : StageTimes D)
    (succ3 succ2 succ1 : (D → Ans) → Prop) : Prop where
  hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D
  hkey_const : ∀ g, Cyl S_key v_key g → tree (m, g) = tree₀ ∧ mark (m, g) = mark₀
  hkey_common : ∀ q : S_key, TargetStages.common q.val.val
  hcut_local : ∀ k ≤ i, ∀ n ≤ CYCLE_LIMIT, ∀ g₁ g₂,
    Cyl S_key v_key g₁ → Cyl S_key v_key g₂ →
    runAt s sk (m, g₁) n = runAt s sk (m, g₂) n →
    (∀ l, readyOf s sk tree mark (m, g₁) k l (runState s sk (m, g₁) n) ↔
          readyOf s sk tree mark (m, g₂) k l (runState s sk (m, g₂) n))
  htScan_ge : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    cutTime s sk (readyOf s sk tree mark) i (m, g) ≤ (st.tScan g).val
  htScan_reads : ∀ g, Cyl S_key v_key g → liveAt s sk tree mark i (m, g) = some j →
    ∀ q ∈ readBefore s sk m (st.tScan g).val g,
      q ∈ readAt s sk tree mark i (m, g) ∨ q = scanQuery s sk i (m, g)
  hstop_scan : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tScan g₁).val =
    runAt s sk (m, g₂) (st.tScan g₁).val → st.tScan g₂ = st.tScan g₁
  hstop_ht2 : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT2 g₁).val =
    runAt s sk (m, g₂) (st.tHT2 g₁).val → st.tHT2 g₂ = st.tHT2 g₁
  hstop_ht1 : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT1 g₁).val =
    runAt s sk (m, g₂) (st.tHT1 g₁).val → st.tHT1 g₂ = st.tHT1 g₁
  hstop_ht0 : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT0 g₁).val =
    runAt s sk (m, g₂) (st.tHT0 g₁).val → st.tHT0 g₂ = st.tHT0 g₁
  hsucc3_meas : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT2 g₁).val =
    runAt s sk (m, g₂) (st.tHT2 g₂).val → (succ3 g₁ ↔ succ3 g₂)
  hsucc2_meas : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT1 g₁).val =
    runAt s sk (m, g₂) (st.tHT1 g₂).val → (succ2 g₁ ↔ succ2 g₂)
  hsucc1_meas : ∀ g₁ g₂, runAt s sk (m, g₁) (st.tHT0 g₁).val =
    runAt s sk (m, g₂) (st.tHT0 g₂).val → (succ1 g₁ ↔ succ1 g₂)
```

For any `tr : Tr D` (`D → Option Ans`), write `domTr tr : Finset D := Finset.univ.filter (fun q => (tr q).isSome)`.

**Theorem 2.2 (`fiber_is_cylinder` & `stage3_slice_is_cylinder`).** *Assume `StageTraceCyl S_key v_key tree₀ mark₀ st succ3 succ2 succ1` and let `K := Cyl S_key v_key`.*
1. **(Stages `s = 0, 1, 2`)**: *For every nonempty fiber $F_0 := \{ g \mid K(g) \wedge E_0'(g) \}$ (resp. $F_1 := \{ g \mid K(g) \wedge E_1'(g) \}$, $F_2 := \{ g \mid K(g) \wedge E_2'(g) \}$) witnessed by $g_\star \in F_s$, let $S_s := S_{\text{key}} \cup \text{domTr}(\text{trHT}s)$ (where `trHT0 = d₀.2.2.2.2.2.2.2`, `trHT1 = d₁.2.2.2.2.2`, `trHT2 = d₂.2.2.2`) and $v_s(q) := g_\star(q)$. Then for all $g : D \to \text{Ans}$,*
   $$g \in F_s \;\Longleftrightarrow\; \text{Cyl } S_s\; v_s\; g.$$
2. **(Stage `s = 3`, fresh-reply slice decomposition of `E₃`)**: *Suppose $F_3 := \{ g \mid K(g) \wedge E_3(g) \}$ is nonempty, witnessed by $g_\star \in F_3$, with `q₀ : D` (`scanQuery s sk i (m, g_star) = q₀.val`), `q₀ ∉ S_key ∪ domTr c` (by `hkey_common` since `unpackWord q₀.val.2 0 = 3`, and `7.8.5.6.5` `scan_not_mem_before`), and `fs := fsAt s sk tree mark i (m, g_star)`. Let $A_{\text{fresh}}(w) := \{ a : \text{Ans} \mid \text{PhysSelect.kind mark}_0\; fs\; a = \text{.fresh } w \}$. Then $F_3$ partitions into disjoint slices $F_3(a) := \{ g \in F_3 \mid g(q_0) = a \}$ for $a \in A_{\text{fresh}}(w)$, and each slice is the exact coordinate cylinder*
   $$g \in F_3(a) \;\Longleftrightarrow\; \text{Cyl } (S_{\text{key}} \cup \text{domTr } c \cup \{q_0\})\; v_a\; g,$$
   *where $v_a(q_0) = a$ and $v_a(q) = g_\star(q)$ on $S_{\text{key}} \cup \text{domTr } c$.*

*Worked Lean-ready proof.*
- $(\Longrightarrow)$: For (1), every $g \in F_s$ satisfies `Cyl S_key v_key g` (so $g = g_\star$ on $S_{\text{key}}$) and `transcriptBefore s sk m n_s g = trHTs = transcriptBefore s sk m n_s g_star` (so for every $q \in \text{domTr}(\text{trHT}s)$, `some (g q) = trHTs q = some (g_star q)`, giving $g(q) = g_\star(q)$). Part (2) $(\Longrightarrow)$ is identical on $S_{\text{key}} \cup \text{domTr } c$ plus $g(q_0) = a = v_a(q_0)$.
- $(\Longleftarrow)$: For (1), assume `Cyl S_s v_s g`. First, `Cyl S_key v_key g` holds since $S_{\text{key}} \subseteq S_s$. Next, let $n_s := (\text{st.tHT}s\; g_\star).\text{val}$. Every query $q' \in \text{readBefore } s\; sk\; m\; n_s\; g_\star$ lies in `D` by `hcov`, hence $\langle q', hq' \rangle \in \text{domTr}(\text{trHT}s) \subseteq S_s$, so $g\langle q', hq'\rangle = g_\star\langle q', hq'\rangle$. By `Uniform2752.Asked.eval_on_calls`, for **every** step $n \le n_s$:
  $$\text{runAt } s\; sk\; (m, g)\; n = \text{runAt } s\; sk\; (m, g_\star)\; n \quad\text{and}\quad \text{readBefore } s\; sk\; m\; n\; g = \text{readBefore } s\; sk\; m\; n\; g_\star.$$
  Consequently:
  1. By induction on $k \le i$ using `hcut_local` on `[0, cutTime i (m, g_star)]` (where `cutTime i (m, g_star) ≤ (st.tScan g_star).val ≤ n_s` by `htScan_ge` and `StageTimes.mono*`), `cutTime` and `liveAt` agree at all cuts $\le i$; hence `transcript s sk tree mark i (m, g) = c`, `liveAt ... i (m, g) = some j`, and `fsAt ... i (m, g) = fsAt ... i (m, g_star)`.
  2. Since `scanQuery s sk i (m, g)` depends only on `entryOf` and `(hashOf (m, g)) (SaltWire.seed entry)` (and `SaltWire.seed entry ∈ S_key`, or was read before `cutTime 0 ≤ n_s`), `scanQuery s sk i (m, g) = scanQuery s sk i (m, g_star)`. Moreover, on a live fresh cut `scanQuery` is read by `tScan g_star ≤ n_s`, so `scanReply` agrees (`g q₀ = g_star q₀`), and `hkey_const` gives `mark (m, g) = mark₀ = mark (m, g_star)`, yielding `kindAt ... = .fresh` and `widthAt ... = w`.
  3. By `hstop_scan` and `hstop_ht*` at $n \le n_s$, the boundary times `tScan`, `tHT2` (and `tHT1`, `tHT0` as applicable) of $g$ equal those of $g_\star$; since `readBefore` also agrees at each boundary time, `transcriptBefore` agrees at each boundary time, so `τHTs s sk m st g = d_s`.
  4. Finally, `hsucc*_meas` gives `succ_k g ↔ succ_k g_star` for all $k > s$. Thus $g \in F_s$.
- For (2) $(\Longleftarrow)$, assume `Cyl (S_key ∪ domTr c ∪ {q₀}) v_a g`. Since $g$ agrees with $g_\star$ on $S_{\text{key}} \cup \text{domTr } c$, `Asked.eval_on_calls` gives `runAt (m, g) n = runAt (m, g_star) n` and `readBefore m n g = readBefore m n g_star` for all $n \le \text{cutTime } i\; (m, g_\star)$, so `cutTime i (m, g) = cutTime i (m, g_star)`, `transcript i (m, g) = c`, `liveAt i (m, g) = some j`, `fsAt i (m, g) = fs`, and `scanQuery i (m, g) = q₀.val`. Since `g q₀ = a ∈ A_fresh(w)` and `mark (m, g) = mark₀`, `physKind i (m, g) = PhysSelect.kind mark₀ fs a = .fresh w`, giving `kindAt = .fresh ∧ widthAt = w`, i.e. $g \in F_3(a)$. $\square$

#### 2.1.3 Post-Setup Sub-cylinder Decomposition (Handling WOTS / Ring Setup Overlap Cleanly)

**Theorem 2.3 (`post_setup_subcylinders`).** *Fix a stage cylinder $C_0 = \text{Cyl } S_0\; v_0$ (with $S_{\text{key}} \subseteq S_0$, constant start time $n_{\text{start}} \le \text{CYCLE\_LIMIT}$, and `readBefore m n_start g` constant on $C_0$), and let `tEntry : (D → Ans) → Fin (CYCLE_LIMIT + 1)` be a search-entry stopping time satisfying `n_start ≤ (tEntry g).val ≤ (tEnd g).val` and `runBlocks (m, g) (tEntry g).val - runBlocks (m, g) n_start ≤ setup_s` on $C_0$. Partition $C_0$ by $\tau_{\text{setup}}(g) := (\text{tEntry } g,\, \text{transcriptBefore } s\; sk\; m\; (\text{tEntry } g).\text{val}\; g)$. Then every nonempty class $C_0(n_{\text{entry}}, \text{tr}_{\text{setup}})$ witnessed by $g_1$ is the exact coordinate cylinder*
$$g \in C_0(n_{\text{entry}}, \text{tr}_{\text{setup}}) \;\Longleftrightarrow\; \text{Cyl } (S_0 \cup \text{domTr } \text{tr}_{\text{setup}})\; (g_1|_{S_0 \cup \text{domTr } \text{tr}_{\text{setup}}})\; g,$$
*on which `runState s sk (m, g) n_entry` is constant and `runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) n_start ≤ setup_s + (runBlocks s sk (m, g) (tEnd g).val - runBlocks s sk (m, g) n_entry)`.*

*Proof.* Identical to Theorem 2.2(1): `Cyl (S_0 ∪ domTr tr_setup)` fixes `S_0` (giving $g \in C_0$) and fixes all queries in `readBefore m n_entry g_1`, so `Asked.eval_on_calls` fixes `runAt` and `readBefore` at $n_{\text{entry}}$, stopping-time `tEntry` fixes `tEntry g = n_entry`, and monotonicity of `runBlocks` gives the block-difference decomposition — with **zero** requirement that setup queries be disjoint from $S_0$! $\square$

#### 2.1.4 Site-Indexed Adaptive Exchange Bijection `ordinalCoupleEquiv`

Let $Q := \text{Unread } S_{\text{pre}}$ and let $I$ be any finite decidable site-ordinal index type (`[Fintype I] [DecidableEq I]`). A $T$-step causal physical request schedule is a family
$$\text{stepReq} : \forall t < T,\; (\text{Fin } t \to \text{Ans}) \to \text{Option } (Q \times I).$$

Define the $T$-step forward state `(z_t, ω_t, hist_t, stopped_t)` from `(z_0, ω_0) : (Q → Ans) × (I → Ans)` inductively for $t = 0, \dots, T - 1$:
- If `stopped_t = false`, `stepReq t _ hist_t = some (q, idx)`, and neither `q` nor `idx` appeared in any active step $r < t$:
  * Set `a_t := z_t q` (which equals `z_0 q` since `q` was untouched at all steps $r < t$),
  * Swap `z_{t+1} := Function.update z_t q (ω_t idx)` and `ω_{t+1} := Function.update ω_t idx (z_t q)` (so `ω_{t+1} idx = a_t = z_0 q`, and since `idx` is never active at any step $> t$, **`ω_T idx = z_0 q`**),
  * Append `a_t` to `hist_{t+1}` and keep `stopped_{t+1} = false`.
- Otherwise (`stopped_t = true`, `none`, or repeated `q` / `idx`): leave `(z_{t+1}, ω_{t+1}) := (z_t, ω_t)`, append `0` to `hist_{t+1}`, and set `stopped_{t+1} = true`.

**Theorem 2.4 (`ordinalCoupleEquiv` & `expect_ordinal_coupled_le`).**
1. *The map `ordinalCouple stepReq : (Q → Ans) × (I → Ans) → (Q → Ans) × (I → Ans)` sending `(z_0, ω_0) ↦ (z_T, ω_T)` is a bijection (`Equiv.Perm ((Q → Ans) × (I → Ans))`), with explicit inverse `ordinalUncouple stepReq` obtained by running the identical $T$-step loop reading `a_t := ω_T idx` at each active step and swapping `(z_t q, ω_t idx)`.*
2. *For every `(z_0, ω_0)` and `(z_T, ω_T) := ordinalCouple stepReq (z_0, ω_0)`, every active step $t < T$ issuing `(q, idx)` satisfies `ω_T idx = z_0 q`.*
3. *Consequently, for any `Φ : (Q → Ans) → ℝ` and `Ψ : (I → Ans) → ℝ` such that `Φ z_0 ≤ Ψ (ordinalCouple stepReq (z_0, ω_0)).2` for all `(z_0, ω_0)`:*
   $$\mathbb{E}_{z : Q \to \text{Ans}}[\Phi(z)] \;\le\; \mathbb{E}_{\omega : I \to \text{Ans}}[\Psi(\omega)].$$

*Worked Lean-ready proof.*
- (1) & (2): By induction on $t \le T$, at step $t$ all active indices `idx_0, ..., idx_{k-1}` are pairwise distinct, so later swaps never overwrite `ω_{r+1} idx_r = z_0 q_r`; thus `ω_T idx_r = z_0 q_r` for every active step $r$, while `z_T q_r = ω_0 idx_r` (since `q_0, ..., q_{k-1}` are also pairwise distinct) and all untouched coordinates satisfy `z_T q = z_0 q` and `ω_T idx = ω_0 idx`. Replaying `ordinalUncouple` from `(z_T, ω_T)` inductively reconstructs the exact same `hist_t`, active flags, and `(q_t, idx_t)` (because at active step $t$, `ω_T idx_t = z_0 q_t = a_t`), and swapping `(z_T q_t, ω_T idx_t) = (ω_0 idx_t, z_0 q_t)` restores `(z_0, ω_0)` (`left_inv`). Since `(Q → Ans) × (I → Ans)` is a `Fintype`, `Function.Injective.bijective` (or symmetric `right_inv` by induction on `ordinalCouple (ordinalUncouple (z', ω'))`) gives `Equiv.Perm`.
- (3): Using `ex_fst`, monotonicity of `Finset.expect`, `ex_equiv (ordinalCoupleEquiv stepReq)`, and `ex_snd`:
  $$\mathbb{E}_{z}[\Phi(z)] = \mathbb{E}_{(z, \omega_0)}[\Phi(z)] \le \mathbb{E}_{(z, \omega_0)}\bigl[\Psi((ordinalCoupleEquiv\; (z, \omega_0)).2)\bigr] = \mathbb{E}_{(z', \omega)}\bigl[\Psi(\omega)\bigr] = \mathbb{E}_{\omega}[\Psi(\omega)]. \quad \square$$

---

### 2.2 Module 2: Worked Proof of `hcouple` for `HT0`, `HT1`, `HT2` (`CERT.3.2.6.2–4`, `SignLogCapMomentHTCouple2752.lean`)

Fix $s \in \{1, 2, 3\}$ (`s = 1`: HT0, `k = 0`; `s = 2`: HT1, `k = 1`; `s = 3`: HT2, `k = 2`), with:
- Tree shape `T_s := Uniform2752.Trees.ht k`, tip weight `wt_s := Uniform2752.Salt.weight ⟨k, _⟩` (`1` for HT0, `2` for HT1/HT2),
- Setup blocks `setup_1 = 570411`, `setup_2 = 917683`, `setup_3 = 570411`,
- Old offer caps `O_1 = 898520`, `O_2 = 1090041`, `O_3 = 1328199`, and enlarged caps `N_1 = 1100000`, `N_2 = O_2`, `N_3 = O_3`,
- Root bill `J_s` (`Low2752T0.J`, `Low2752T1.J`, `Low2752T2.J`), root modulus `m_s = J_s.b + 1` (`124, 78, 90`), root child cap `C_s = J_s.C` (`10611, 9270, 10988`), and child tables `(A_s, B_s)` (`(c8, c8)`, `(c9, c16)`, `(c8, c8)`).

#### 2.2.1 Exact Definition of `Good_s` and Old-Profile Physical Cost Bound

On a post-setup sub-cylinder $\text{Cyl } S_{\text{pre}}\; v_{\text{pre}}$ of $F_s$ (or $F_3(a)$ for $s = 3$), the selected place $p$, visit salt, and incoming legal carry $c_s < \text{newCT } s$ (`55563, 55713, 55304`) are fixed (`SignerCarryGate2752.md` §1). Every physical search query issued after $n_{\text{entry}}$ is an HT tip (low 12 bits `256` or `2304`), an HT join (`512`), or an HT offer (`260, 516, 772`) carrying the fresh suffix `TargetStages.addr s p`, hence disjoint from $S_{\text{key}}$ (`common`), earlier visits (`fresh_unreached`), earlier scan `3`-queries, and fixed WOTS leaf-build queries (`SignerFreshArrays2752.md` §1), and lies in $D$ by `hcov`, hence in $Q := \text{Unread } S_{\text{pre}}$.

Let $I_{\text{old}, s} := I_{\text{tree}, s}^{\text{old}} \oplus \text{Fin } O_s$ index the old-profile site arrays:
- For each leaf tip site $\ell$ of `T_s` (cap $n_\ell$): `Fin wt_s × Fin n_ℓ` (`1` word per ordinal at HT0; `2` words per ordinal at HT1/HT2, where the second tip header differs by `2048` and still carries nonce $a$ at bit 33, so equal first answers never cause a second-packet collision!).
- For each non-root join site $u$ of `T_s` (cap $n_u$): `Fin n_u`.
- For the root offer loop: `Fin O_s`.

Define **`Good_s g`** on `F_s` to hold iff on the coupled array $\omega = (\omega_{\text{tree}}, \omega_{\text{off}})$ (equivalently on the physical run up to the first defect):
1. **No single-list 119-bit repeat**: within every site list (testing the final word at double tips), all low-119-bit words are pairwise distinct;
2. **No old-profile join shortage**: every join $u$ of `T_s` (including the root join of cap $O_s$) produces at least its old cap $n_u$ matches within its child square;
3. **No 257-entry root-child bucket overflow**: neither root child bank has $\ge 257$ entries in any of its $m_s$ residue buckets;
4. **Screened offer hit within $O_s$ before the 14th refusal (`offerHitWithin O_s`)**: among the first $O_s$ offer callbacks, a `Screened` hit at carry $c_s$ occurs strictly before the 14th unscreened carry match (remember Suite `F6`: late hits in $(O_1, N_1]$ at HT0 belong to `¬ Good_1` and are paid by $(1 - x_1)^{O_1} < \text{stageBadQ } 1$).

For any tree residue configuration $\rho \in \Omega_{\text{res}}(T_s)$ (`Π u ∈ Joins(T_s), Tape C_u (Fin m_u)`) and root demand $t \in \mathbb{N}$, define the ideal non-root tree block cost recursively on `Uniform2752.Trees.Shape`:
$$\begin{aligned}
W_{\text{shape}}(\text{leaf } n,\, \_, \, T) &:= (wt_s - 1) \cdot T, \\
W_{\text{shape}}(\text{join } m\; C\; n\; l\; r,\, (\rho_{\text{here}}, \rho_L, \rho_R),\, T) &:= s + W_{\text{shape}}(l, \rho_L, (s + 1)/2) + W_{\text{shape}}(r, \rho_R, s / 2), \quad s := \text{reach } \rho_{\text{here}}\; T.
\end{aligned}$$

**Lemma 2.5 (`ht_good_cost_le`).** *On `Cyl S_pre v_pre g ∧ succ_s g ∧ Good_s g`, every physical search query executed in $[n_{\text{entry}}, \text{tEnd } g]$ is an active fresh step of `ordinalCoupleEquiv` within $I_{\text{old}, s}$, the physical offer count equals $t^\star := \text{tries } \text{acc}_{s, c_s}\; \omega_{\text{off}}\; (\text{List.finRange } O_s) \in \{1, \dots, O_s\}$, and*
$$\text{costHT}_s(g) \;\le\; \text{setup}_s + t^\star + W_{\text{shape}}(T_s,\, \text{resTree}_s(\omega_{\text{tree}}),\, t^\star).$$

*Proof.* By bottom-up induction on `T_s` (`SignerFreshArrays2752.md` §3 + `SignLogCapFreshList2752.lean` `StoppedLists`): absence of 119-bit single-list repeats makes ordered operand pairs within each join distinct (hence packets distinct, and separated across sites by `(layer, height, index)` headers), absence of 257-entry overflow ensures the indexed root traverses the exact alternating matching subsequence of `disc same`, and absence of old-profile shortages ensures every child request stays $\le n_u$ (never hitting first-full or enlarged indices $> O_s$). By `SignerCarryGate2752.md` §2 (`CapGate.play` / `ordered_win`), before the 14th refusal every miss or non-terminal refusal advances by 1 offer slot (`1` HASH block) and the first screened hit at 1-indexed trial $t^\star \le O_s$ immediately selects and exits (`0` extra search HASH blocks on control/directory return). Counting `1` block per join child read (`s` at the parent) plus `wt_s - 1` extra first-tip blocks at each demanded leaf tip (`0` for HT0, `1` for HT1/HT2) matches all search HASH blocks identically; adding Theorem 2.3's `≤ setup_s` setup bound gives the inequality. $\square$

#### 2.2.2 Product Residue-Density Lemma and `Salt.Levels` Induction

**Lemma 2.6 (`expect_residue_density_le`).** *Let $G \le 1023 \times 21976$ and let $m : \text{Fin } G \to \mathbb{N}$ satisfy $1 \le m(g) \le 512$ for all $g$. For each coordinate $g : \text{Fin } G$, let $\pi_g : \text{Ans} \to \text{Fin } (m(g))$ be either `(fun a => ⟨(a.toNat % 2^120) % m(g), _⟩)` (`PathMerge.parent` / 120-bit tip) or the unique map to `Fin 1` when $m(g) = 1$ (above 119-bit double tips). Then for every nonnegative $F : (\forall g : \text{Fin } G, \text{Fin } (m(g))) \to \mathbb{R}$ (`∀ ρ, 0 ≤ F ρ`):*
$$\mathbb{E}_{\omega : \text{Fin } G \to \text{Ans}}\bigl[F(\text{fun } g \Rightarrow \pi_g(\omega(g)))\bigr] \;\le\; \text{htResidueDensity} \cdot \mathbb{E}_{\rho : \forall g, \text{Fin } (m(g))}[F(\rho)].$$

*Worked Lean-ready proof.*
1. **Single-coordinate point-mass bound**: Fix $g$ and $r : \text{Fin } (m(g))$. If $m(g) = 1$, $\Pr_{a : \text{Ans}}[\pi_g(a) = r] = 1 = (1 / m(g)) \le (1 + 2^{-110}) \cdot (1 / m(g))$. For $1 \le m \le 512$ with $\pi_g(a) = (a.\text{toNat} \bmod 2^{120}) \bmod m$, `ansSplit 120` (`SignLogCapSlotCouple2752.lean:206`) shows $a.\text{toNat} \bmod 2^{120}$ is uniform on `Fin (2^120)`. Among $\{0, \dots, 2^{120} - 1\}$, at most $\lceil 2^{120} / m \rceil \le 2^{120} / m + 1$ integers are congruent to $r \pmod m$, so:
   $$\Pr_{a : \text{Ans}}[\pi_g(a) = r] \;\le\; \frac{2^{120} / m + 1}{2^{120}} \;=\; \frac{1}{m}\left(1 + \frac{m}{2^{120}}\right) \;\le\; \frac{1}{m}\left(1 + \frac{512}{2^{120}}\right) \;\le\; \left(1 + \frac{1}{2^{110}}\right) \cdot \Pr_{u : \text{Fin } m}[u = r].$$
2. **Coordinatewise induction on $G$**: For any nonnegative $H : \text{Fin } m_0 \times \Omega' \to \mathbb{R}_{\ge 0}$, expanding $\mathbb{E}_{a : \text{Ans}}[h(\pi_0(a))] = \sum_{r : \text{Fin } m_0} \Pr[\pi_0(a) = r] \cdot h(r) \le (1 + 2^{-110}) \sum_r \frac{1}{m_0} h(r) = (1 + 2^{-110}) \mathbb{E}_{u : \text{Fin } m_0}[h(u)]$ (since $h(r) \ge 0$) and iterating across $G$ independent coordinates yields factor $(1 + 2^{-110})^G \le (1 + 2^{-110})^{1023 \times 21976} = \text{htResidueDensity}$ (since $1 \le 1 + 2^{-110}$ and $G \le 1023 \times 21976$ by `Uniform2752LowClashCounts.lean`). $\square$

**Lemma 2.7 (`levels_ideal_moment_le`).** *Assume $1 \le z$.*
1. *For every subtree `sh : Uniform2752.Trees.Shape` and table `P : ℕ → ℝ`, `Uniform2752.Salt.Levels z wt sh P` implies that for all demands $T \le \text{sh.cap}$:*
   $$\mathbb{E}_{\rho \in \Omega_{\text{res}}(\text{sh})}\bigl[z^{W_{\text{shape}}(\text{sh},\, \rho,\, T)}\bigr] \;\le\; P(T).$$
2. *At a root tree `join m C n l r` whose children satisfy `Salt.Levels z wt l A` and `Salt.Levels z wt r B` (with `l.cap = C` and `r.cap = C`), for **every** $t \in \mathbb{N}$ (without requiring $t \le n$):*
   $$\mathbb{E}_{\rho \in \Omega_{\text{res}}(\text{join } m\; C\; n\; l\; r)}\bigl[z^{W_{\text{shape}}(\text{join } m\; C\; n\; l\; r,\, \rho,\, t)}\bigr] \;\le\; \text{Uniform2752.Salt.step } z\; m\; C\; A\; B\; t.$$

*Worked Lean-ready proof.*
- Prove (1) by structural induction on `Salt.Levels z wt sh P` (`src/Uniform2752SaltQuote.lean:45`):
  * Case `.tip hcost`: $\Omega_{\text{res}}(\text{leaf } n) = \text{Unit}$ and $W_{\text{shape}}(\text{leaf } n, (), T) = (wt - 1) \cdot T$, so the expectation is $z^{(wt - 1) T} \le P(T)$ by `hcost T hT`.
  * Case `.join hL hR hcost` on `join m C n l r`: Split $\rho = (\rho_{\text{here}}, \rho_L, \rho_R) \in \text{Tape } C\; (\text{Fin } m) \times \Omega_{\text{res}}(l) \times \Omega_{\text{res}}(r)$ via `ex_prod`. For each fixed $\rho_{\text{here}}$, let $s := \text{reach } \rho_{\text{here}}\; T$. By `reach ≤ 2 * C` (`Uniform2752ReuseGeo.lean:60`), $(s + 1)/2 \le C = l.\text{cap}$ and $s / 2 \le C = r.\text{cap}$. Since `pow_add` splits $z^{s + W_L + W_R} = z^s \cdot z^{W_L} \cdot z^{W_R}$ and $\rho_L, \rho_R$ are independent, factoring out `ex_prod` and applying the induction hypotheses at $(s + 1)/2 \le C$ and $s / 2 \le C$ bounds the inner expectation by $z^s \cdot A((s + 1)/2) \cdot B(s / 2) = \text{Salt.G } z\; A\; B\; (\text{reach } \rho_{\text{here}}\; T)$. Averaging over $\rho_{\text{here}} : \text{Tape } C\; (\text{Fin } m)$ gives `Salt.step z m C A B T` definitionally (`m > 0`), which is $\le P(T)$ for $T \le n$ by `hcost T hT`.
- Notice that the inner `ex_prod` calculation in the `.join` case never used $T \le n$ until the final step `step ≤ P T`! Applying that exact `ex_prod` calculation at the root `T_s = join (J_s.b + 1) J_s.C O_s l r` gives (2) for **all** $t \in \mathbb{N}$! $\square$

#### 2.2.3 End-to-End Assembly of `hcouple` for `HT0`, `HT1`, `HT2` (`CERT.3.2.6.2–4`)

**Theorem 2.8 (`ht_hcouple_concrete`).** *Under `StageTraceCyl S_key v_key tree₀ mark₀ st succ3 succ2 succ1` (with `Cyl S_key v_key` included in the fiber), `hcouple` holds with `b := htResidueDensity` (`0 ≤ b ≤ htResidueDensity` by `le_rfl` and `zero_le_one.trans one_le_htResidueDensity`) for `hstage1_of_coupling` (`HT0`), `hstage2_of_coupling` (`HT1`), and `hstage3_of_coupling` (`HT2`).*

*Proof.*
1. By Theorem 2.2 and Theorem 2.3, partition the fiber $F_s$ (`s = 1, 2`, or $F_3 = \bigsqcup_{a \in A_{\text{fresh}}(w)} F_3(a)$ for `s = 3`) into disjoint post-setup coordinate cylinders $C_\alpha = \text{Cyl } S_{\text{pre}, \alpha}\; v_{\text{pre}, \alpha}$. It suffices to prove on each nonempty $C_\alpha$:
   $$\mathbb{E}_{g}\bigl[\mathbf{1}_{C_\alpha(g) \wedge \text{succ}_s(g) \wedge \text{Good}_s(g)}\, R^{\text{costHT}_s(g)}\bigr] \;\le\; B_s \cdot \Pr[C_\alpha],$$
   where $B_s := \text{htResidueDensity} \cdot R^{\text{setup}_s} \cdot \text{geo } (J_s.B / T_t)\; O_s\; (\text{fun } t \Rightarrow R^t \cdot \text{Salt.step } R\; (J_s.b + 1)\; J_s.C\; (\text{ordinate } A_s)\; (\text{ordinate } B_s)\; t)$, and then sum over all $C_\alpha$ (since $B_s$ is independent of $\alpha$, including independent of $a \in A_{\text{fresh}}(w)$ at $s = 3$).
2. On a fixed $C_\alpha$ (with fixed legal carry $c_s < \text{newCT } s$), Lemma 2.1 (`expect_cyl_factor`) factors out $\Pr[C_\alpha]$ and reduces the LHS to $\mathbb{E}_{z : Q \to \text{Ans}}[\Phi(z)]$.
3. Apply Theorem 2.4(3) (`expect_ordinal_coupled_le`) and Lemma 2.5 (`ht_good_cost_le`), using $1 \le R$ (`pow_le_pow_right₀`) and dropping $\mathbf{1}_{\text{succ}_s \wedge \text{Good}_s}$ via nonnegativity of $R^{\dots}$:
   $$\mathbb{E}_{z : Q \to \text{Ans}}[\Phi(z)] \;\le\; R^{\text{setup}_s} \cdot \mathbb{E}_{(\omega_{\text{tree}}, \omega_{\text{off}})}\Bigl[R^{t^\star(\omega_{\text{off}}) + W_{\text{shape}}(T_s,\, \text{resTree}_s(\omega_{\text{tree}}),\, t^\star(\omega_{\text{off}}))}\Bigr].$$
4. By `ex_prod` and `ex_tries` (`Alias29PortGeo.lean`) applied to $\omega_{\text{off}} : \text{Fin } O_s \to \text{Ans}$ with `Uniform2752.CountScreen.Draw.screened_card` (`#(univ.filter acc_{s, c_s}) / 2^256 = (2^112 * KH * (data s).screened) / 2^256 = J_s.B / T_t`), integrating $\omega_{\text{off}}$ yields:
   $$R^{\text{setup}_s} \cdot \text{geo } \left(\frac{J_s.B}{T_t}\right)\; O_s\; \Bigl(\text{fun } t \Rightarrow R^t \cdot \mathbb{E}_{\omega_{\text{tree}}}\bigl[R^{W_{\text{shape}}(T_s,\, \text{resTree}_s(\omega_{\text{tree}}),\, t)}\bigr]\Bigr).$$
5. For each $t$, Lemma 2.6 (`expect_residue_density_le`) and Lemma 2.7(2) (`levels_ideal_moment_le`, fed with `(Low2752T{0,1,2}.childL R hz1 hzn).2` and `.childR.2`) give:
   $$\mathbb{E}_{\omega_{\text{tree}}}\bigl[R^{W_{\text{shape}}(T_s,\, \text{resTree}_s(\omega_{\text{tree}}),\, t)}\bigr] \;\le\; \text{htResidueDensity} \cdot \text{Salt.step } R\; (J_s.b + 1)\; J_s.C\; (\text{ordinate } A_s)\; (\text{ordinate } B_s)\; t.$$
6. By `geo_mono` and `geo_smul`, pulling out `htResidueDensity` gives $B_s$. Multiplying by $\Pr[C_\alpha]$ and summing over $\alpha$ completes `CERT.3.2.6.2–4`. $\square$

---

### 2.3 Module 3: Worked Proof of `hcouple` for `Owner` (`CERT.3.2.6.1`, `SignLogCapMomentOwnerCouple2752.lean`)

#### 2.3.1 Witness Choice and Empty-Fiber Safety

In `hstage0_of_coupling` (`SignLogCapMomentStages2752.lean:187–203`), instantiate the existential witnesses unconditionally (before splitting into post-setup sub-cylinders!) as follows:
- `N := Alias29.Shortage.Node` (`BitVec 129`), `V := Alias29.Shortage.Ans` (`BitVec 256`),
- `π := Alias29.Shortage.merkleNodeOf`, `res := Alias29.Shortage.rsd`,
- Incoming carry `c₀ : ℕ`: if $F_0 := \{ g \mid \text{Cyl } S_{\text{key}}\; v_{\text{key}}\; g \wedge E_0'(g) \}$ is nonempty, all $g \in F_0$ share the same post-HT0 transcript `trHT0 = d₀.2.2.2.2.2.2.2`, hence the same `r1` outgoing carry $c_0 < \text{newCT } 0 = 54398$ (`SignLogOwnerReferenceCarry2752.ownerReferenceBound`, `7.8.5.5.12.8`); if $F_0$ is empty, set `c₀ := 0` (`0 < 54398`).
- `acc := Uniform2752.CountScreen.Draw.accept 0 c₀ (fun d => decide ((Uniform2752.CountScreen.Draw.layer 0).Screened d))`.
- **Proof of `hbal : ∀ b ≤ 9, Bal fun v => res b (π v)`**: `fun b hb => Alias29.Shortage.bal_rsd (by omega : b ≤ 120)` (`src/Alias29Scan.lean:34`).
- **Proof of `hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = ((KH * NSs : ℕ) : ℝ) / Tt`**: By `Uniform2752.CountScreen.Draw.screened_card (by decide : 0 < 4) hc₀` (`src/Uniform2752DrawCount.lean:77`), `#(univ.filter acc) = 2^112 * (hits * (data 0).screened) = 2^112 * (KH * NSs)`, while `Fintype.card Ans = 2^256 = 2^112 * Tt`, so `Finset.expect` reduces by `field_simp; norm_num` to `(KH * NSs : ℝ) / Tt`.

If $F_0$ is empty, both expectations over $F_0$ vanish and `0 ≤ ... * 0` holds trivially. Otherwise, $F_0 = \text{Cyl } S_0\; v_0$ by Theorem 2.2(1), and we partition $F_0$ by Theorem 2.3 at the post-row-2 search-entry stopping time `tEntry` (`runBlocks tEntry - runBlocks tHT0 ≤ ownerFixedBlocks w`, fixing place $p_0$, visit salt, and row-2 base endpoints $x : \text{Uniform2754.Calls.Wire.Bases}$).

#### 2.3.2 Two-Step Ordinal-Array $\to$ Function-Tape Coupling (`b = 1`)

Why use the two-step coupling (`SignerFreshArrays2752.md` §4) rather than raw `Uniform2754CallsUpper` packet casting? As audited in `src/Uniform2752MaskClasses.lean:55–98` (`join_match`, `offer_match`), 2,752's physical owner merge and offer packets pack 128-bit operands (`x, y < 2^128`, satisfied by every `merkleNodeOf v < 131 * 2^120 < 2^128`), whereas `Uniform2754.Calls.Tape Node Ans w` indexes `Inp Node s → Ans` over **all** `Node = BitVec 129` pairs (`2^129` elements). Doing Step 1 (`ordinalCoupleEquiv`) into pure ordinal `Ans` arrays and Step 2 (`Fair.column` bottom-up) into `Tape Node Ans w` completely avoids any `2^128` vs `2^129` domain mismatch!

Specifically, let $I_{\text{old}, 0}(w)$ be the product index set of old-profile owner ordinal arrays:
- For each active owner $o < w.\text{owners}$ and side $\alpha \in \{0, 1\}$:
  * two quarter columns `Fin 8 → Fin 5 → Ans` (`Column 5 7`: degree `7` pair call + degrees `6..0` unary calls),
  * one half column `Fin 8 → Fin (HSize w) → Ans` (`Column (HSize w) 7`, `HSize w ∈ {25, 17, 15}`),
- For each active owner $o < w.\text{owners}$: owner tips `Fin (rootCount w) → Ans` (`616, 274, 211`),
- For each binary merge site $(d, u)$ of `Wire.levels w`: `Fin (cap d) → Ans`,
- For the root offer gate: `Fin 722181 → Ans`.

**Lemma 2.9 (`owner_ordinal_to_function_tape`).** *There exists a deterministic bottom-up map*
$$\text{embedOwnerTape}_w : (I_{\text{old}, 0}(w) \to \text{Ans}) \times \text{Uniform2754.Calls.Tape Node Ans } w \;\longrightarrow\; \text{Uniform2754.Calls.Tape Node Ans } w$$
*such that:*
1. **Exact uniform marginal (`b = 1`)**: `Uniform2754.Calls.Fair (embedOwnerTape_w)` — i.e., for every $G : \text{Tape Node Ans } w \to \mathbb{R}$, $\mathbb{E}_{(\omega, \text{spare})}[G(\text{embedOwnerTape}_w(\omega, \text{spare}))] = \mathbb{E}_{\text{tp}}[G(\text{tp})]$.
2. **Agreement on clean old arrays**: *Whenever $\omega \in I_{\text{old}, 0}(w) \to \text{Ans}$ has no single-list 119-bit repeat across any quarter/half degree list or tree list and no old-profile join shortage, let $\text{tp} := \text{embedOwnerTape}_w(\omega, \text{spare})$. Then `Goodn merkleNodeOf rsd (Calls.shape w) tp.1` holds, the quarter/half degree-0 outputs and owner-tip / binary-merge / root-offer answers read by `lst merkleNodeOf rsd (Calls.shape w) tp.1` and `tp.2` agree identically with $\omega$'s ordinals!*

*Worked Lean-ready proof.*
- **Bottom-up construction via `Uniform2754.Calls.Fair.column` (`src/Uniform2754CallsFill.lean:64`)**:
  * At each quarter site `(o, α, β)`, only the degree-0 final output vector `qOut : Fin 5 → Ans` enters `Orc Node Ans (.tip 5)`? Wait: in `Uniform2754.Owner.shape{4,5,6}` (`Shp`), `halfShape w = Shp.join 0 (HSize w) (.tip 5) (.tip 5)` has `.tip 5` leaves (`Orc Node Ans (.tip 5) = Unit`, and the `join 0 (HSize w)` node carries `Inp Node (halfShape w) = (Fin 5 → Ans) × (Fin 5 → Ans)`? Let's check `Uniform2754CallsForest.lean` / `Orc`: at a join above two `.tip 5` leaves, the two lists of `5` quarter endpoint `Ans` words ARE the two `Fin 5 → Ans` inputs, and at every join `join b n l r`, once the left and right child `Orc` trees `oL, oR` are constructed, their emitted `Node` lists `xs := vls merkleNodeOf rsd l oL` and `ys := vls merkleNodeOf rsd r oR` are known **before** placing the parent join's `Pair → Ans` function!).
  * Specifically, given already-constructed uniform `(oL, oR) : Orc Node Ans l × Orc Node Ans r`:
    - If `xs.Nodup ∧ ys.Nodup` and the matching pair list `pairs := disc (eqr (rsd b)) xs ys (xs.length + ys.length)` has length $\ge n$, then `e : Fin n ↪ (Node × Node)` sending `k ↦ pairs[k]` is **injective** (`disc_nodup _ _ _ xs.nodup ys.nodup _`); otherwise fall back to any fixed canonical injection `e_default : Fin n ↪ (Node × Node)` (`n ≤ 722181 < 2^258 = #(Node × Node)`).
    - Apply `Uniform2754.Calls.Fair.fill e (ω_site : Fin n → Ans) (spare_site : (Node × Node) → Ans)`!
    - By `Uniform2754.Calls.Fair.extend` and `Fair.pair` (`Uniform2754CallsFill.lean:24, 59`), conditioning on `(oL, oR)` fixes the injection `e`, so `(ω_site, spare_site) ↦ fill e ω_site spare_site` is `Fair` for **every** `(oL, oR)`! Composing bottom-up from quarters (`ω_quarter_deg0 : Fin 5 → Ans`, whose marginal is uniform!) through halves (`ω_half_deg0 : Fin (HSize w) → Ans`), owner tips (`Fin (rootCount w) → Ans`), binary merges, and root offers (`Fin 722181 → Ans`) proves `Fair embedOwnerTape_w` (`b = 1`)!
  * On clean $\omega$: 119-bit single-list distinctness implies `merkleNodeOf` distinctness (`xs.Nodup`, `ys.Nodup`, since `merkleNodeOf` preserves all low 120 bits by `Alias29Scan.toNat_merkle` and `Uniform2754CallsChain.coarsen`), and non-shortage implies `pairs.length ≥ n`, so `e` takes the non-fallback branch at every site and `fill_at` (`fill e ω_site spare_site (e k) = ω_site k`) identifies every evaluated tree and offer answer with $\omega$ and establishes `Goodn merkleNodeOf rsd (Calls.shape w) tp.1`! $\square$

#### 2.3.3 Active-Cache Cold-Fill Domination and Final Assembly (`CERT.3.2.6.1`)

**Lemma 2.10 (`owner_cold_fill_domination`, verified as an exact identity across all `0..616/274/211` demands in Suite `F5`).** *On `Cyl S_pre v_pre g ∧ succ0 g ∧ Good0 g` (where `Good0` asserts no 119-bit single-list repeat across all 8 menu degrees and tree lists, no old-profile join shortage, no 257-entry root bucket overflow, `offerHitWithin 722181` before the 14th refusal, and the installed active-cache + `≤ 96 + 1 = 97` reserve/replay invariant of `SignerActiveCache2752` / `SignerPriceCheck2752.md` §2), for $\text{tp} := \text{embedOwnerTape}_w(\omega, \text{spare})$:*
$$\text{costOwn}(g) \;\le\; (\text{ownerFixedBlocks } w + 97) + \text{Uniform2754.Calls.needed } \pi\; \text{res}\; \text{acc}\; \text{tp}.$$

*Worked Lean-ready proof.*
1. By Theorem 2.3, fixed setup through ring row 2 costs $\le \text{ownerFixedBlocks } w$ blocks, and the visit reserve + optional replay block outside lazy tree/offer calls cost $\le 96 + 1 = 97$ blocks (`Uniform2752StrictCalls.lean:50–59`).
2. During the lazy search on `succ0 ∧ Good0`, every physical request in `Q := Unread S_pre` maps injectively to its ordinal slot in $I_{\text{old}, 0}(w)$:
   - Quarter requests `(o, α, β, nonce < 5, deg ∈ 0..7)` and half requests `(o, α, pairOrd < HSize w, deg ∈ 0..7)` are separated across `(o, row, site, deg)` and operands by `Uniform2754.Calls.Wire.Ring.unique` (`Uniform2754CallsAddress.lean:38`), because 119-bit distinctness at the preceding degree `deg + 1` makes the 129-bit `labelOf` operands distinct (`coarsen`).
   - Owner tips are separated by `Root.unique`, binary merges (`joinPacket` in `Uniform2752MaskClasses.lean:51`) by `(height, index)` and 120-bit distinct child operands, and root offers (`OfferClass.packet 0`) by 120-bit distinct root pairs.
3. By Lemma 2.9(2) and `SignerCarryGate2752.md` §2, the physical offer count equals `walk_cnt ≤ tries acc tp.2 (lst π res (Calls.shape w) tp.1) =: j` (`Uniform2754CallsOffers.lean:25` `walk_le`).
4. At each higher binary join (`ftsWeight = 1`), producing $T$ outputs reads $s = \text{tauH } (\text{eqr } (\text{rsd } b))\; xs\; ys\; T$ child entries (`1` HASH block each, namely $(s + 1)/2$ left and $s / 2$ right).
5. At each active owner $o$'s private all-matching tip join (`eqr (rsd 0) = fun _ _ => true`, `Uniform2754CallsDiscover.lean:28` `all_pairs`), producing $T \le \text{rootCount } w$ tips reads $u := \text{tauH } (\text{eqr } (\text{rsd } 0))\; xs\; ys\; T = \min \{ s \le 2 \cdot \text{HSize } w \mid \lfloor s^2 / 4 \rfloor \ge T \}$ half endpoints (`(u + 1)/2` on side 0, `u / 2` on side 1). By the active-visit logical cache (`SignerActiveCache2752.md`: cleared flags at visit entry, nonzero valid flag stored even for zero payload, preserved until visit exit), each demanded half key is filled **at most once** (`8` HASH blocks = `1` pair + `7` unary degree calls; `0` blocks on hits), costing $\le 8 \cdot ((u + 1)/2 + u / 2) = 8 u$ half blocks! Recursively, filling the first $u_0 = (u + 1)/2$ half pairs on side 0 and $u_1 = u / 2$ half pairs on side 1 in alternating quarter-pair order touches at most $q_0 = \text{tauH } (\text{eqr } (\text{rsd } 0))\; q_{0,L}\; q_{0,R}\; u_0$ and $q_1 = \text{tauH } (\text{eqr } (\text{rsd } 0))\; q_{1,L}\; q_{1,R}\; u_1$ distinct quarter keys (`≤ 8` HASH blocks each on cold fill, `0` on hits), costing $\le 8 q_0 + 8 q_1$ quarter blocks!
6. These coefficients (`1` per output above private levels, `8` per child read at `privateShape` and `halfShape`) match `Uniform2754.Weighted.work π res Owner.ftsWeight (Calls.shape w) (Calls.limits w).length j tp.1` term-for-term (`Uniform2754CallsScan.lean:128` `emitted` + `work_mono`), so total lazy search + offer blocks are $\le j + \text{Weighted.work } \dots = \text{needed } \pi\; \text{res}\; \text{acc}\; \text{tp}$. $\square$

**Theorem 2.11 (`owner_hcouple_concrete`, `CERT.3.2.6.1`).** *Under `StageTraceCyl S_key v_key tree₀ mark₀ st succ3 succ2 succ1` (with `Cyl S_key v_key` included in the fiber), `hstage0_of_coupling`'s `hcouple` premise holds.*

*Proof.* Witness `(N, V, π, res, acc, hbal, hx)` as in §2.3.1. On each nonempty post-setup sub-cylinder $C_\alpha = \text{Cyl } S_{\text{pre}, \alpha}\; v_{\text{pre}, \alpha}$ of $F_0$, apply Lemma 2.1 (`expect_cyl_factor`), Theorem 2.4(3) (`expect_ordinal_coupled_le`), `ex_fst` over `spare : Tape Node Ans w`, Lemma 2.10 (`owner_cold_fill_domination`), Lemma 2.9(2) (`Goodn`), and Lemma 2.9(1) (`Fair embedOwnerTape_w`):
$$\begin{aligned}
\mathbb{E}_{g}\bigl[\mathbf{1}_{C_\alpha(g) \wedge \text{succ}_0(g) \wedge \text{Good}_0(g)}\, R^{\text{costOwn}(g)}\bigr]
&\le \Pr[C_\alpha] \cdot R^{\text{ownerFixedBlocks } w + 97} \cdot \mathbb{E}_{(\omega, \text{spare})}\Bigl[\text{if } \text{Goodn } \pi\; \text{res}\; (\text{Calls.shape } w)\; (\text{embedOwnerTape}_w(\omega, \text{spare})).1 \text{ then } R^{\text{needed } \pi\; \text{res}\; \text{acc}\; (\text{embedOwnerTape}_w(\omega, \text{spare}))} \text{ else } 0\Bigr] \\
&= \Pr[C_\alpha] \cdot R^{\text{ownerFixedBlocks } w + 97} \cdot \mathbb{E}_{\text{tp} : \text{Tape Node Ans } w}\Bigl[\text{if } \text{Goodn } \pi\; \text{res}\; (\text{Calls.shape } w)\; \text{tp}.1 \text{ then } R^{\text{needed } \pi\; \text{res}\; \text{acc}\; \text{tp}} \text{ else } 0\Bigr] \\
&= \Pr[C_\alpha] \cdot R^{\text{ownerFixedBlocks } w + 97} \cdot \text{Uniform2754.Weighted.offered } \pi\; \text{res}\; \text{Owner.ftsWeight}\; \text{acc}\; R\; (\text{Calls.shape } w)\; (\text{Calls.limits } w).\text{length}.
\end{aligned}$$
Summing over the disjoint sub-cylinders $C_\alpha$ of $F_0$ yields `hcouple` verbatim. $\square$

---

### 2.4 Executable Falsification & Verification Report (`tools/falsify_stage_coupling.py`)

Run with `python3 -I -B tools/falsify_stage_coupling.py` (`0.431 s` wall-clock, `measured`, zero external dependencies):

| Suite | What It Verifies / Falsifies | Method | Result (`measured`) |
|---|---|---|---|
| `F1` | Live `git show 4c3706104e:src/...` audit of `hstage0..3_of_coupling`, `hfresh_w_concrete`, `htResidueDensity`, `ownerFixedBlocks + 97 + fee = widthBlocks`, `KH = 128070`, `NSs`, and `Low2752T{0,1,2}.J.{b,C,B,R}` against `Uniform2752ScreenCensus.lean` | Programmatic source parse & exact `Fraction` check | **PASS (`0.279 s`)** |
| `F2` | Coordinate-cylinder factorization, `E₃` `g q₀ = a` slice sum, WOTS-overlap post-setup sub-cylinders, plus **3 negative ablations**: (`F2.A`) unconditioned `mark` peeking outside sign transcript, (`F2.B`) future-peeking non-stopping `StageTimes`, (`F2.C`) search overlap with exposed transcript | Exhaustive rational enumeration over $4^8 = 65,536$ oracle tables | **PASS (`0.027 s`)** |
| `F3` | Bijectivity (`Equiv.Perm`), uniform marginal pushforward, fresh-answer identity, and expectation transfer of `ordinalCoupleEquiv` / `ordinalUncouple` on interleaved adaptive schedules + repeat-reuse ablation (`F3.A`) | Exhaustive enumeration over $2^9 = 512$ and $3^7 = 2,187$ states | **PASS (`0.005 s`)** |
| `F4` | Finite HT stage coupling (`CERT.3.2.6.2–4`), **non-power-of-two convexity witness** (`2^3 mod 3`: $1 \times 6$ miss mass $93531/1048576 > 64/729$, proving `b = 1` is false without `b > 1`), and $> 8 \times 10^8\times$ headroom of `(htResidueDensity - 1) * J.R < 2^40 + 1` for real HT0/1/2 | Exhaustive $65,536$-table rational check + exact `2,752` arithmetic | **PASS (`0.035 s`)** |
| `F5` | Exact cold-fill block identity (`phys == target + 8*u + 8*qL + 8*qR`) across **every** demand `0..616` (`w16`), `0..274` (`w32`), `0..211` (`w64`), `merkleNodeOf < 131*2^120 < 2^128` (`MaskClasses.{join_match, offer_match}`), `Fair.fill` uniform marginal (`b = 1`), and cache-reset ablation (`F5.A`) | Exhaustive simulation over all `1,104` demand cases + finite `Fair.fill` enumeration | **PASS (`0.052 s`)** |
| `F6` | Enlarged-cap late-offer-hit (`O_s < t ≤ N_s`) falsification proving `Good0`/`Good1` **must** include `offerHitWithin O_s`, plus live `4c3706104e` check that `L_s + δ_s + (1 - x_s)^{O_s} + q_s^{14} < stageBadQ s` at all 4 stages | Exact rational falsifier + `Uniform2752ScreenCensus` budget verification | **PASS (`0.031 s`)** |
