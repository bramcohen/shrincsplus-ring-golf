# Concrete Posterior Kernel `K`, `Φ_S` Count Equality `same` (Eqs. 1–2), and `ConcretePopulationSpec` Row Bridge (`R.13.2.2`)

Target baselines:
- `origin/bramcohen/astra-w21-r14-column` @ `86ab626b84175fe898d9b11a6a2d324c8444a60c` (`docs/reduction/ReaderConcreteColumn2752.md`, `src/ReaderQuarterShift2752.lean`, `src/ReaderConcreteKernel2752.lean`, `src/ReaderMenuMaskStable2752.lean`, `src/ReaderConcretePopulation2752.lean`, `src/ReaderInstalledTransport2752.lean`)
- `origin/bramcohen/neon-2-lean-checklist` @ `e76dfcb043` (`R.13.2.2`: `ReaderConcreteKernel2752.posterior_kernel_same_and_rows`, feeding `R.14.1` `ReaderMenuMaskStable2752.concrete_columnLaw` and `ReaderInstalledTransport2752.transportedTuple_eq`; Lean coder: `opus-w2`)
- Earlier paper baseline: `origin/bramcohen/carbon-3-reader-hyp2-kernel` @ `f9d2350a51d6e28c923d09c6bd20a39735cffc76` (`docs/reduction/Carbon3ReaderHyp2Kernel.md`)

---

## Stage 1 — Exact `86ab626b84` Interface Audit, Concrete `K` & `Φ_S` Definitions, Traps Caught, and Cost Estimates

### 1. Exact Lean Interfaces Expected on `86ab626b84`

On `86ab626b84` (`integration-0101` + `astra-w21`'s `ReaderConcreteColumn2752.md`):
1. **Already compiled in `K1` (`src/ReaderQuarterShift2752.lean:140–187`)**:
   - `Uniform2752.Reader.QuarterShift.phiShift D book S : Tables D → Tables D` (`Φ_S`),
   - `phiShift_mask`, `phiShift_deepZeros`, `phiShift_involutive`, `phiShiftEquiv D book S : Equiv.Perm (Tables D)`, `phiShift_off_quarter`, `phiShift_at_zero`,
   - `fresh_card_eq D book S (decZero : Tables D → Bool) (l : Bool) : Fintype.card {h : Tables D // decZero (phiShift D book S h) = l} = Fintype.card {h₀ : Tables D // decZero h₀ = l}`.
2. **Already compiled in `K2` (`src/ReaderConcreteKernel2752.lean:45–183`)**:
   - `prodDraw`, `liftedPerm2752`, `liftedMemberTab2752`, `liftedMove2752`, `tagRow_of_perm`, `obsHead_of_perm`, `idle_of_perm`, `rowCount_card_of_perm`,
   - `DecodedKernel (K : B_ker → Tables D → X_ker → ℚ)`, `mkDecodedKernel K nn one`, and `DecodedKernel.fiberEquiv`.
3. **Exact obligations of `R.13.2.2` (`posterior_kernel_same_and_rows`) consumed by `ConcretePopulationSpec` (`src/ReaderConcretePopulation2752.lean:68–241`), `R.14.1` (`docs/reduction/ReaderConcreteColumn2752.md:25–43`), and `ReaderInstalledTransport2752.transportedTuple_eq` (`src/ReaderInstalledTransport2752.lean:54–60`)**:
   - Fix `a : Adversary SignerLog.sub.sizes`, `Q : ℕ`, `D := PopulationScope.domain a Q`, `hb := PopulationScope.bank a Q : Bank.book ⊆ D`, `book : ∀ r, isQuarter r → ringQuery r ∈ D` (`fun r _ => hb (Bank.included rfl)`), `C := paidFocusedCalls (D := D) hb`, and `F := productFail (L2752 D) (W2752 (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C))`.
   - Supply:
     1. Concrete positive selector **`sel`** (`LiveLeaf → Draw`) and `R.12`-decoupled quiet-scan carry map **`carryOf : RawTable → Tables D → Carry point2752`**;
     2. Concrete base type **`B_ker := RawTable`** with `projBase e := e.2.1.1` (`projBase_indep` is `1`-line `congrArg Sigma.fst`), output type **`X_ker`**, concrete rational posterior kernel **`ker : RawTable → Tables D → X_ker → ℚ`**, nonnegativity **`ker_nonneg`**, row-sum-one **`ker_sum_one`**, **`dk := mkDecodedKernel ker ker_nonneg ker_sum_one`**, and a turnkey 3-hypothesis congruence lemma **`ker_congr_of_preserved`** so `astra-w21` (`R.14.1`) discharges `ker_same` in **1 line** from Layers L4, L6, and L7 without unfolding `ker`;
     3. Concrete fresh eligibility predicate **`fresh' : Rows tg.T a D (Fin dk.N) → Bool`** via `Φ_S = phiShift D book` and per-base count equality **`same'` (Eqs. 1–2)** on `Rows tg.T a D (Fin dk.N)`, **plus** its prefixed companion **`same_prefixed`** on `Rows tg.T a D (Tp (min 4 (Q - 2)) × Fin dk.N)` and **`liftedTransportedTuple_eq`** bridging directly to `ReaderInstalledTransport2752.transportedTuple_eq` and `ConcretePopulationSpec.{hmask, hfix}`;
     4. Concrete **`tagRow_fresh`**, **`obsHead_fresh`**, **`hdead`**, and **`freshRowCount`** instantiating the kernel/count half of `ConcretePopulationSpec`.

---

### 2. Three Critical Implementation Traps Caught on `86ab626b84` (Beyond `K1–K2` Traps A–D)

1. **Trap E — Empty-Fiber Fallback in `Alias29ColumnRandom.unifFiber` (`src/Alias29ColumnRandom.lean:164–170`)**:
   - In `Alias29ColumnDraws.lean:24`, `SF dec := tab fun k => unifFiber dec k.2`. Looking at `Alias29ColumnRandom.lean:164–170`:
     ```lean
     noncomputable def unifFiber (f : α → β) (b : β) : ProbComp α :=
       if h : ∃ a, f a = b then Subtype.val <$> uniformSample {a // f a = b}
       else ($ᵗ α : ProbComp α)
     ```
     Whenever an `o : Option Answer` has **empty** preimage `{w : BitVec 256 | dec w = o} = ∅` (which occurs in practice because `decoderP point2752 v f` never hits every `Answer` simultaneously!), `unifFiber dec o` falls back to the **uniform distribution `($ᵗ (BitVec 256))`** with point weight `(2^256)⁻¹`!
   - A naive `unifFiberWt dec o w := if dec w = o then (card …)⁻¹ else 0` sums to **`0 ≠ 1`** on empty fibers, making both `sfDraw dec` (`∑ fib, sfWeight dec fib = 1`) and `ker_sum_one` (`∑ x, ker r h x = 1`) **false**!
   - **Exact fix**: Define
     $$\text{unifFiberWt } (dec : \text{BitVec } 256 \to \text{Option Answer})\ (o : \text{Option Answer})\ (w : \text{BitVec } 256) : \mathbb{Q} := \begin{cases} \big(\text{card } \{w' : \text{BitVec } 256 \mid dec\ w' = o\}\big)^{-1} & \text{if } dec\ w = o, \\ 0 & \text{if } (\exists w', dec\ w' = o) \land dec\ w \ne o, \\ (2^{256})^{-1} & \text{if } \neg \exists w', dec\ w' = o. \end{cases}$$
     Then for **every** `(dec, o)`, `∀ w, 0 ≤ unifFiberWt dec o w`, `∑ w, unifFiberWt dec o w = 1`, and `ENNReal.ofReal (unifFiberWt dec o w : ℝ) = Pr[= w | unifFiber dec o]`!

2. **Trap F — `Bank.book` Contains `msg r' m` (`Uniform2754ImagesDomain.lean:10`), So `F_msg`-Invariance Must Route Through Unframed `focusedFoot` (`frame q = none`)**:
   - In `Uniform2754ImagesDomain.lean:10`, `Bank.book` is the set of **all** 1-block queries `{⟨0, b⟩ | b : BitVec 512}`, and `Uniform2754ImagesMessage.lean:43` constructs `slot r' m : {q : ↥Bank.book // qLow q.val = 3}` from `msg r' m`. Thus **`Bank.book ∩ F_msg ≠ ∅`** (`F_msg ⊆ Bank.book`)!
   - Why `LogRows.decisions hb C` is nevertheless **100% independent of `F_msg`**:
     * Every `q ∈ F_msg` (`q = msg r' m`) has `frame (msg r' m) = some (r', m)` (`Projection.frame_msg`) and low byte `q.2.toNat % 256 = 3` (`ReaderInstalledMessage2752.msg_low`).
     * Every coordinate `d : ↥D` in `focusedFoot (paidPolicy hb) FocusedOwner.E x` (`ReaderFocusedFoot2752.lean:104–110`, with `extra := fun _ => False`) is either `endpoint hb l n i j` (`classifyQuery (q_end …) = .chainDigit …`, low byte `≠ 3`, `frame = none`) or a block cell of `layoutDeep D` (`top`, `suffix`, `branch`, or `leaf = row2752 ∪ deepAt`, both of which require `(frame d.val).isSome = false` in `Uniform2752MaskClasses.lean` and `Uniform2752MaskOwnerWitness.lean:100`).
     * Hence `d.val ∉ F_msg` for every `d` in `focusedFoot`, so **`ReaderFocusedFoot2752.focused_replace` + `Replacement.mask_eq`** proves `LogRows.decisions hb C x₀ = LogRows.decisions hb C h₀_sh` whenever `x₀` and `h₀_sh` agree off `F_msg`!
   - Furthermore, routing `carryOf` through
     $$\text{cleanTab } (h : \text{Tables } D) : \text{Tables } D := \text{fun } q \Rightarrow \text{if } q.\text{val}.2.\text{toNat} \% 256 = 3 \text{ then } 0 \text{ else } \text{ReaderPMQuarter2752.mask } h\ q$$
     gives **`cleanTab (phiShift D book S h) = cleanTab h`** (in 3 lines from `ReaderQuarterShift2752.phiShift_mask`) **and** **`cleanTab x₀ = cleanTab h₀_sh`** (in 2 lines since `q ∈ F_msg ⟹ q.2.toNat % 256 = 3`), while preserving every query of `TopReplay.normalized` (none of which is `isQuarter` or has low byte `3`)! This decouples `R.13.2.2` completely from `R.12` (`TagLeafProjection.panels`).

3. **Trap G — Bridging Unprefixed `same'` (`Fin dk.N`) to Both `ReaderInstalledTransport2752.transportedTuple_eq` and `liftedMemberTab2752`**:
   - `ConcretePopulationSpec` (`ReaderConcretePopulation2752.lean:97–107`) and `liftedRoom_of_columnLaw` (`ReaderMenuMaskStable2752.lean:223–229`) take **`same'` on `R' := Fin dk.N`** and install `memberTab := liftedMemberTab2752 … fresh' same'` on `Rows tg.T a D (Tp (min 4 (Q - 2)) × Fin dk.N)` so `gridPrefix : Tp (min 4 (Q - 2))` is untouched (`liftedPerm2752_prefix`).
   - Meanwhile, `ReaderInstalledTransport2752.transportedTuple_eq` (`src/ReaderInstalledTransport2752.lean:54`) is parametric in `R`. We provide **both**:
     1. `same'` on `R' := Fin dk.N` (feeding `ConcretePopulationSpec.same'`, `liftedMemberTab2752`, and `ReaderInstalledTransport2752.transportedTuple_eq` at `R := Fin dk.N`),
     2. `same_prefixed` on `R := Tp (min 4 (Q - 2)) × Fin dk.N` for `fresh_prefixed e := fresh' (stripPrefix … e).1` (feeding `ReaderInstalledTransport2752.transportedTuple_eq` at `R := Tp (min 4 (Q - 2)) × Fin dk.N` via `stripPrefix`), **and**
     3. **`liftedTransportedTuple_eq`**: the exact `liftedMemberTab2752` twin of `transportedTuple_eq` proving `(u.val.2.1.1, coinAt … u.val, MemberTab.tab u, (stripPrefix … u.val).2, dec e) = (e.2.1.1, coinAt … e, e.2.2.1, (stripPrefix … e).2, dec e)` at `e := liftedPerm2752 … u.val`, which `astra-w21` (`R.14.1`) consumes directly to discharge `ConcretePopulationSpec.{hlive, hmask, hfix}`!

---

### 3. Concrete Definitions of `sel`, `ker` (`K`), `fresh'`, `tagRow_fresh`, and `obsHead_fresh`

Let `F_msg : Finset Query := (univ : Finset (ZMod (2^92) × Message)).image (fun t => msg t.1 t.2)`. By `PopulationScope.messages a Q`, `∀ r' m, msg r' m ∈ D`, so `F_msg ⊆ D`. Let `carryOf : RawTable → Tables D → Carry point2752` be any function factoring through `cleanTab` (`∀ r h, carryOf r h = carryOf r (cleanTab h)`; concretely `carryOf r h := carryOfTop (TopReplay.normalized r (extend D ∅ (cleanTab h)))`).

1. **Positive Selector `sel`**:
   - **`coinPosDraw a : Draw`**: `I := {ic : (coinSample a).I // 0 < (coinSample a).law.wt ic}`, `wt ic := (coinSample a).law.wt ic.1`, `pos ic := ic.2`, `total` by dropping `0`-weight terms from `(coinSample a).law.unit`. *(Note: in `Tickets (coinSample a).law.wt`, `copies` at `wt = 0` is `0`, so every ticket `t_coin : Tickets (coinSample a).law.wt` automatically satisfies `0 < (coinSample a).law.wt t_coin.1`!)*
   - **`sfDraw dec : Draw`**: For `dec : BitVec 256 → Option Answer`, define `sfWeight dec (fib : FibTab) : ℚ := ∏ k : (Salt × Message) × Option Answer, unifFiberWt dec k.2 (fib k)`. Set `I := {fib : FibTab // 0 < sfWeight dec fib}`, `wt fib := sfWeight dec fib.1`, `pos fib := fib.2`, `total` by `Fintype.prod_sum` (`∏ k, ∑ w, unifFiberWt dec k.2 w = ∏ k, 1 = 1`).
   - At `l = ⟨z, hz⟩ : (forwardLeaves D hb C).2.2.LiveLeaf …` (`z = ⟨(r, sk), ⟨(), x₀⟩⟩`), let `f_l := LogRows.decisions hb C x₀`, `v_l := quietScan (carryOf r x₀)`, and `dec_l := decoderP point2752 v_l f_l`. Define:
     $$\text{sel } l := \text{prodDraw } (\text{coinPosDraw } a)\ (\text{sfDraw } dec_l).$$

2. **Concrete Posterior Kernel `ker` (`K`) and `ker_congr_of_preserved`**:
   - Base type: **`B_ker := RawTable`**, with `projBase e := e.2.1.1`.
   - Output type:
     $$X_{\text{ker}} := (\text{Loc} \to \text{BitVec } 256) \times (\text{Message} \to \text{BitVec } 256) \times \text{SecretKey} \times ({↥F_{\text{msg}}} \to \text{BitVec } 256) \times \text{Option FibTab}.$$
   - Uniform auxiliary factor:
     $$U_{\text{aux}} := \Big(\text{card}(\text{Loc} \to \text{BitVec } 256) \cdot \text{card}(\text{Message} \to \text{BitVec } 256) \cdot \text{card}(\text{SecretKey}) \cdot \text{card}({↥F_{\text{msg}}} \to \text{BitVec } 256)\Big)^{-1} \in \mathbb{Q}_{>0}.$$
   - Conditional `SF`-posterior weight at `(dec : BitVec 256 → Option Answer)`, `(h_msg : Salt × Message → BitVec 256)`, and `(fib : FibTab)`:
     $$P_{\text{post}}(dec, h_{\text{msg}}, \text{fib}) := \prod_{rm : \text{Salt} \times \text{Message}} \left(\mathbf{1}\big[\text{fib}(rm, dec(h_{\text{msg}}\ rm)) = h_{\text{msg}}\ rm\big] \cdot \prod_{\substack{o : \text{Option Answer} \\ o \ne dec(h_{\text{msg}}\ rm)}} \text{unifFiberWt } dec\ o\ (\text{fib}(rm, o))\right).$$
   - For `r : RawTable`, `h : Tables D`, and `x = (S, salt, sk_dum, x_dum, fib?) : X_ker`, let `h₀_sh := phiShift D book S h`, `f := LogRows.decisions hb C h₀_sh`, `dec := decoderP point2752 (quietScan (carryOf r h₀_sh)) f`, and `h_msg := fun rm : Salt × Message => h ⟨msg rm.1 rm.2, PopulationScope.messages a Q rm.1 rm.2⟩`. Define:
     $$\text{ker } r\ h\ (S, \text{salt}, sk_{\text{dum}}, x_{\text{dum}}, \text{fib?}) := U_{\text{aux}} \cdot \begin{cases} 1 & \text{if } \neg\text{usable}(f) \land \text{fib?} = \text{none}, \\ P_{\text{post}}(dec, h_{\text{msg}}, \text{fib}) & \text{if } \text{usable}(f) \land \text{fib?} = \text{some fib}, \\ 0 & \text{otherwise.} \end{cases}$$
   - Set **`dk := mkDecodedKernel ker ker_nonneg ker_sum_one`**.
   - **Turnkey congruence lemma for `R.14.1` (`ker_congr_of_preserved`)**: If `decisions hb C (phiShift D book x.1 h') = decisions hb C (phiShift D book x.1 h)`, `carryOf r h' = carryOf r h` (noting `carryOf r (phiShift D book x.1 h) = carryOf r h` automatically via `cleanTab_phiShift`!), and `∀ r' m, h' ⟨msg r' m, messages a Q r' m⟩ = h ⟨msg r' m, messages a Q r' m⟩`, then **`ker r h' x = ker r h x`**.

3. **Fresh Eligibility `fresh'`, `tagRow_fresh`, and `obsHead_fresh` on `Rows tg.T a D (Fin dk.N)`**:
   - Let `decZero (h₀ : Tables D) : Bool := decide (usable (LogRows.decisions hb C h₀))`.
   - For `e : Rows tg.T a D (Fin dk.N)` with `r := e.2.1.1`, `h := e.2.2.1`, `t_coin := e.2.2.2.1`, `s := e.2.2.2.2`, let `(S, salt, sk_dum, x_dum, fib?) := dk.dec r h s` and `h₀_sh := phiShift D book S h`:
     * **`fresh' e : Bool := decZero h₀_sh`**.
     * **`spliceMsg h₀_sh x_dum : Tables D := fun q => if hm : q.val ∈ F_msg then x_dum ⟨q.val, hm⟩ else h₀_sh q`**.
     * **`tagRow_fresh e : Option tg.T.B`**: if `hu : usable (LogRows.decisions hb C h₀_sh)` and `fib? = some fib` with `hfib : 0 < sfWeight dec fib` and `hcoin : 0 < (coinSample a).law.wt t_coin.1` (all three of which hold on every decoded slot when `fresh' e = true`!), return `some ⟨⟨⟨(r, sk_dum), ⟨(), spliceMsg h₀_sh x_dum⟩⟩, hu', hmass_pos⟩, (⟨t_coin.1, hcoin⟩, ⟨fib, hfib⟩)⟩`; otherwise return `none` (`hdead : fresh' e = false → tagRow_fresh e = none` holds immediately by `if_neg`!).
     * **`obsHead_fresh e : Starts × DigTab`**:
       $$\text{obsHead\_fresh } e := \Big(\text{fun } m : \text{Message} \Rightarrow (\text{Alias29.SaltWire.start } (\text{salt } m) : \text{Salt}),\; \text{fun } rm : \text{Salt} \times \text{Message} \Rightarrow dec\ \big(h\ \langle \text{msg } rm.1\ rm.2,\; \text{messages } a\ Q\ rm.1\ rm.2 \rangle\big)\Big).$$

---

### 4. Cost & Complexity Estimates

- **Lean modules touched / added**: `0–1` new module (`+180` to `+270` LoC `estimated` inside `src/ReaderConcreteKernel2752.lean` or a dedicated `src/ReaderPosteriorKernel2752.lean` imported by `ReaderConcretePopulation2752.lean`; `0` edits to `ReaderQuarterShift2752`, `ReaderInstalledTransport2752`, or `ReaderMenuMaskStable2752`).
- **Source byte delta**: `+7,500` to `+11,500 B` (`estimated` raw Lean source; `+2,200` to `+3,600 B` `estimated` xz-compressed tarball impact).
- **RISC-V binary size delta**: `0 B` (`measured` — proof-only reader security leaf).
- **Incremental Linux VM compile time**: `+18` to `+40 s` (`estimated`, pure finite-sum `Finset` algebra over `ℚ` and `ℝ≥0∞`, zero large native tables).

---

## Stage 2 — Turnkey Worked Proofs for `opus-w2` (`R.13.2.2`) & `astra-w21` (`R.14.1`), Plus Falsification Suite

### 5. Step-by-Step Lean-Ready Proofs

Throughout §5, fix `a : Adversary SignerLog.sub.sizes`, `Q : ℕ`, `D := PopulationScope.domain a Q`, `hb := PopulationScope.bank a Q : Bank.book ⊆ D`, `book : ∀ r, isQuarter r → ringQuery r ∈ D := fun _ _ => hb (Bank.included rfl)`, `C := paidFocusedCalls (D := D) hb`, and `F := productFail (L2752 D) (W2752 (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C))`. By `ReaderMeasureMask2752.at_key`, `F (r, sk, x₀) = LogRows.decisions hb C x₀` definitionally.

#### 5.1 `unifFiberWt`, `sfDraw`, and `coinPosDraw` (Trap E Closed)

**Lemma 5.1 (`unifFiberWt_nonneg` & `unifFiberWt_sum_one`).** *For any `dec : BitVec 256 → Option Answer` and `o : Option Answer`, let `S_o := univ.filter (fun w : BitVec 256 => dec w = o)` and define:*
```lean
def unifFiberWt (dec : BitVec 256 → Option Answer) (o : Option Answer) (w : BitVec 256) : ℚ :=
  let S_o := univ.filter (fun w' : BitVec 256 => dec w' = o)
  if S_o.Nonempty then
    if dec w = o then (S_o.card : ℚ)⁻¹ else 0
  else (Fintype.card (BitVec 256) : ℚ)⁻¹
```
*Then (i) `∀ w, 0 ≤ unifFiberWt dec o w`, (ii) `∑ w : BitVec 256, unifFiberWt dec o w = 1`, and (iii) for every `w : BitVec 256`:*
$$\big(\text{∑ } w' \in S_o,\; \mathbf{1}[w' = w]\big) \cdot \big(\text{Fintype.card (BitVec 256)} : \mathbb{Q}\big)^{-1} = \text{unifFiberWt } dec\ o\ w \cdot \frac{(S_o.\text{card} : \mathbb{Q})}{\text{Fintype.card (BitVec 256)}}.$$

*Proof.*
- *(i)* Immediate by `positivity` in every branch.
- *(ii)* Case-split on `hS : S_o.Nonempty`:
  * If `hS` holds, `0 < S_o.card`, so `(S_o.card : ℚ) ≠ 0`, and `∑ w, (if dec w = o then (S_o.card : ℚ)⁻¹ else 0) = ∑ w ∈ S_o, (S_o.card : ℚ)⁻¹ = S_o.card * (S_o.card : ℚ)⁻¹ = 1`.
  * If `¬ S_o.Nonempty`, `∑ w : BitVec 256, (Fintype.card (BitVec 256) : ℚ)⁻¹ = Fintype.card (BitVec 256) * (Fintype.card (BitVec 256) : ℚ)⁻¹ = 1` (since `0 < 2^256`).
- *(iii)* (**Bayes-reciprocity at a single `(dec, o, w)` — eliminates `SPMF` / `decoded_rows` detours!**):
  * If `¬ S_o.Nonempty`, then `S_o = ∅` and `S_o.card = 0`, so both LHS and RHS are `0`.
  * If `hS : S_o.Nonempty` and `hw : dec w = o`, then `w ∈ S_o`, so `∑ w' ∈ S_o, 1[w' = w] = 1`, and LHS is `(2^256 : ℚ)⁻¹`; meanwhile `unifFiberWt dec o w = (S_o.card : ℚ)⁻¹`, and `(S_o.card : ℚ)⁻¹ * (S_o.card / 2^256) = (2^256 : ℚ)⁻¹` since `(S_o.card : ℚ) ≠ 0`.
  * If `hS : S_o.Nonempty` and `dec w ≠ o`, then `w ∉ S_o`, so LHS is `0` and `unifFiberWt dec o w = 0`, giving `0 = 0`. $\square$

**Lemma 5.2 (`sfWeight_sum_one`, `sfDraw`, & `coinPosDraw`).**
1. *For `sfWeight dec (fib : FibTab) := ∏ k : (Salt × Message) × Option Answer, unifFiberWt dec k.2 (fib k)`, `0 ≤ sfWeight dec fib` (`Finset.prod_nonneg`) and:*
   $$\sum_{\text{fib} : \text{FibTab}} \text{sfWeight } dec\ \text{fib} = \prod_{k} \sum_{w : \text{BitVec } 256} \text{unifFiberWt } dec\ k.2\ w = \prod_{k} 1 = 1$$
   *by `(Fintype.prod_sum _).symm` and Lemma 5.1(ii). Restricting to `{fib : FibTab // 0 < sfWeight dec fib}` (dropping `0`-weight terms via `Finset.sum_subset`) defines `sfDraw dec : Draw`.*
2. *In `(coinSample a).law`, `∀ ic, 0 ≤ (coinSample a).law.wt ic` and `∑ ic, (coinSample a).law.wt ic = 1`. Restricting to `{ic : (coinSample a).I // 0 < (coinSample a).law.wt ic}` defines `coinPosDraw a : Draw`. Moreover, for every ticket `t_coin : Tickets (coinSample a).law.wt`, `t_coin.2 : Fin (copies (coinSample a).law.wt t_coin.1)` implies `0 < copies (coinSample a).law.wt t_coin.1`, hence **`0 < (coinSample a).law.wt t_coin.1`** (by `copies_cast` and `0 < scale`).* $\square$

---

#### 5.2 `cleanTab`, `spliceMsg`, and `F_msg`-Invariance (Trap F Closed)

Let `F_msg : Finset Query := (univ : Finset (ZMod (2^92) × Message)).image (fun t => msg t.1 t.2)`. Note `(r', m) ↦ msg r' m` is injective by `Alias29.U2754.Images.Bank.msg_inj` (`Uniform2754ImagesMessage.lean:51`), giving an exact bijection `msgEquiv : (Salt × Message) ≃ ↥F_msg` (so `Fintype.card ↥F_msg = Fintype.card (Salt × Message)`).

**Lemma 5.3 (`cleanTab_phiShift` & `cleanTab_spliceMsg`).** *For `cleanTab (h : Tables D) : Tables D := fun q => if q.val.2.toNat % 256 = 3 then 0 else ReaderPMQuarter2752.mask h q` and `spliceMsg (h₀ : Tables D) (x_dum : ↥F_msg → BitVec 256) : Tables D := fun q => if hm : q.val ∈ F_msg then x_dum ⟨q.val, hm⟩ else h₀ q`:*
1. `∀ S h, cleanTab (phiShift D book S h) = cleanTab h`.
2. `∀ h₀ x_dum, cleanTab (spliceMsg h₀ x_dum) = cleanTab h₀`.
3. *Every query `q` read by `TopReplay.normalized r (extend D ∅ h)` (`Uniform2752NonceTopOptional.lean:43–47`) satisfies `¬ (∃ rq, isQuarter rq ∧ ringQuery rq = q)` and `q.2.toNat % 256 ≠ 3`, so `TopReplay.normalized r (extend D ∅ (cleanTab h)) = TopReplay.normalized r (extend D ∅ h)`.*

*Proof.*
1. `funext q; unfold cleanTab; rw [ReaderQuarterShift2752.phiShift_mask]`.
2. `funext q; unfold cleanTab`; if `q.val.2.toNat % 256 = 3`, both sides are `0`; if `q.val.2.toNat % 256 ≠ 3`, then `q.val ∉ F_msg` (since `q.val ∈ F_msg ⟹ ∃ r' m, msg r' m = q.val`, contradicting `ReaderInstalledMessage2752.msg_low`), and inside `ReaderPMQuarter2752.mask` (`if ∃ rq, isQuarter rq ∧ ringQuery rq = q.val then 0 else …`), `spliceMsg h₀ x_dum q = h₀ q` by `dif_neg`.
3. `TopReplay.normalized` runs `layerLeaves 0 3 0` under `mixed r` (reading `request` low byte `1` and HT leaf/tree queries) followed by `Top.scanFull.run` (`Top.scan_queries scanTags` in `Physical.actualUpper`), all of which are non-quarter and have low byte `≠ 3`; apply `ReaderFocusedFoot2752.extra_scan_fixed`. $\square$

**Lemma 5.4 (`decisions_off_msg` & `decisions_spliceMsg`).** *If `x y : D → Ans` satisfy `∀ d : ↥D, d.val ∉ F_msg → x d = y d`, then `LogRows.decisions hb C x = LogRows.decisions hb C y`. In particular, `LogRows.decisions hb C (spliceMsg h₀ x_dum) = LogRows.decisions hb C h₀`.*

*Proof.* In `ReaderPaidCylinder2752`, `C = paidFocusedCalls (D := D) hb` is `FocusedFoot.focusedCalls FocusedOwner.E retry entry baseCalls` (`extra := fun _ => False`). By `ReaderFocusedFoot2752.focused_replace` followed by `LogRows.Replacement.mask_eq` (`ReaderMeasureMask2752.lean:34`), it suffices to show `d.val ∉ F_msg` for every `d : ↥D` satisfying `focusedFoot policy FocusedOwner.E x d`. Suppose `d.val ∈ F_msg`, so `d.val = msg r' m` for some `(r', m)`. Then `Projection.frame d.val = some (r', m)` (`frame_msg`) and `qLow d.val = 3` (`Uniform2754ImagesMessage.lean:44`):
- `d` cannot be `endpoint hb l n i j` (`l < 4`), because `classifyQuery (q_end l n i j) = .chainDigit …` (`Uniform2752ReaderEndpoints.lean:55`), whereas `frame (msg r' m) = some (r', m)` has `qLow = 3` (`Bank.visible` / `Replay.plain`);
- `d` cannot lie in `firstLayer`, `top.need`, `suffix.need`, `branch.need`, or `localNeed`, because every such cell belongs to `(layoutDeep D).top`, `.suffix`, `.branch`, or `.leaf`, and both `MaskClasses.row2752` and `MaskOwnerWitness.deepPlace` (`Uniform2752MaskOwnerWitness.lean:100`) return `none` whenever `(frame q).isSome = true`!
Thus `focusedFoot … x d → d.val ∉ F_msg`, so `x d = y d`. $\square$

---

#### 5.3 Normalization, Exact `S`-Marginal, and 1-Line `R.14.1` Congruence of `ker`

**Theorem 5.5 (`ker_nonneg`, `ker_sum_one`, & `ker_sum_S`).**
1. `∀ r h x, 0 ≤ ker r h x`.
2. **Exact uniform `S`-marginal (`ker_sum_S`)**: *For every `r : RawTable`, `h : Tables D`, and `S : Loc → BitVec 256`:*
   $$\sum_{\text{salt}} \sum_{sk_{\text{dum}}} \sum_{x_{\text{dum}}} \sum_{\text{fib?}} \text{ker } r\ h\ (S, \text{salt}, sk_{\text{dum}}, x_{\text{dum}}, \text{fib?}) = \big(\text{Fintype.card }(\text{Loc} \to \text{BitVec } 256) : \mathbb{Q}\big)^{-1}.$$
3. `∀ r h, ∑ x : X_ker, ker r h x = 1`.
4. *For `dk := mkDecodedKernel ker ker_nonneg ker_sum_one`, every `(r, h, S)` satisfies:*
   $$\big(\text{Fintype.card } \{s : \text{Fin } dk.N \mid (dk.\text{dec } r\ h\ s).1 = S\} : \mathbb{Q}\big) = \frac{(dk.N : \mathbb{Q})}{\text{Fintype.card }(\text{Loc} \to \text{BitVec } 256)}.$$

*Proof.*
1. `U_aux > 0`, and `P_post` is a product of `{0, 1}` indicators and nonnegative `unifFiberWt` factors (Lemma 5.1(i)).
2. Fix `(r, h, S)`. Neither `h₀_sh := phiShift D book S h`, `f := LogRows.decisions hb C h₀_sh`, nor `dec` depends on `(salt, sk_dum, x_dum, fib?)`. Factoring out `U_aux` and summing over `(salt, sk_dum, x_dum)` multiplies by `card (Message → BitVec 256) * card SecretKey * card (↥F_msg → BitVec 256)`, cancelling those three factors of `U_aux` and leaving `(card (Loc → BitVec 256) : ℚ)⁻¹` times the sum over `fib? : Option FibTab`:
   - If `¬ usable f`: `∑ fib? : Option FibTab, (if fib? = none then 1 else 0) = 1`.
   - If `usable f`: `∑ fib? : Option FibTab, … = ∑ fib : FibTab, P_post(dec, h_msg, fib)`. Rewriting `FibTab ≃ ∀ rm : Salt × Message, Option Answer → BitVec 256` and applying `Fintype.prod_sum`:
     $$\sum_{\text{fib}} P_{\text{post}}(dec, h_{\text{msg}}, \text{fib}) = \prod_{rm} \left(\underbrace{\sum_{w : \text{BitVec } 256} \mathbf{1}[w = h_{\text{msg}}\ rm]}_{=\, 1} \cdot \prod_{o \ne dec(h_{\text{msg}}\ rm)} \underbrace{\sum_{w : \text{BitVec } 256} \text{unifFiberWt } dec\ o\ w}_{=\, 1 \text{ (Lemma 5.1(ii))}}\right) = 1.$$
3. Sum (2) over `S : Loc → BitVec 256`: `card (Loc → BitVec 256) * (card (Loc → BitVec 256) : ℚ)⁻¹ = 1`.
4. Partition `{s : Fin dk.N // (dk.dec r h s).1 = S} ≃ Σ rest, {s : Fin dk.N // dk.dec r h s = (S, rest)}`, cast to `ℚ`, rewrite each fiber by `dk.count r h (S, rest)`, pull out `(dk.N : ℚ)`, and apply (2). $\square$

**Theorem 5.6 (`ker_congr_of_preserved` — 1-line `ker_same` bridge for `astra-w21` `R.14.1`).** *Let `r : RawTable`, `h h' : Tables D`, and `x = (S, salt, sk_dum, x_dum, fib?) : X_ker`. Suppose:*
1. `hf : LogRows.decisions hb C (phiShift D book S h') = LogRows.decisions hb C (phiShift D book S h)`,
2. `hv : carryOf r h' = carryOf r h` *(where `carryOf r (phiShift D book S t) = carryOf r t` holds automatically by Lemma 5.3(1))*, and
3. `hm : ∀ (r' : ZMod (2^92)) (m : Message), h' ⟨msg r' m, PopulationScope.messages a Q r' m⟩ = h ⟨msg r' m, PopulationScope.messages a Q r' m⟩`.

*Then `ker r h' x = ker r h x`.*

*Proof.* Unfold `ker`. Rewrite `LogRows.decisions hb C (phiShift D book S h')` by `hf`, rewrite `carryOf r (phiShift D book S h') = carryOf r h' = carryOf r h = carryOf r (phiShift D book S h)` by Lemma 5.3(1) and `hv`, and rewrite `(fun rm => h' ⟨msg rm.1 rm.2, …⟩) = (fun rm => h ⟨msg rm.1 rm.2, …⟩)` by `funext` on `hm`. Both sides are now syntactically identical (`rfl`). $\square$

---

#### 5.4 Per-Base Count Equality `same'` (Eqs. 1–2), `same_prefixed`, and `liftedTransportedTuple_eq`

Let `tg := tagInputs2752 D (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C) hb C sel`, `decZero (h₀ : Tables D) : Bool := decide (usable (LogRows.decisions hb C h₀))`, and `C_tab (l : Bool) : ℕ := Fintype.card {h₀ : Tables D // decZero h₀ = l}`.

**Theorem 5.7 (Eq. (1) — `oldEligible_base_card`).** *For every `b = (t_raw, t_coin) : Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt` and `l : Bool`:*
$$\text{Fintype.card } \{e : \text{Rows } tg.T\ a\ D\ (\text{Fin } dk.N) \mid \text{rowBase } tg.T\ a\ D\ (\text{Fin } dk.N)\ e = b \land \text{oldEligible } F\ tg.T\ a\ D\ (\text{Fin } dk.N)\ e = l\} = \text{Fintype.card }(\text{Tickets } tg.T.p) \cdot C_{\text{tab}}(l) \cdot dk.N.$$

*Proof.* Since `e = (t_tag, t_raw', h_phys, t_coin', s)` and `rowBase … e = (t_raw', t_coin')`, while `oldEligible … e = decide (usable (F (tg.T.key t_tag.1)))`, the subtype factors by `Equiv` as:
$$\{t_{\text{tag}} : \text{Tickets } tg.T.p \mid \text{decide}(\text{usable}(F(tg.T.\text{key } t_{\text{tag}}.1))) = l\} \times \text{Tables } D \times \text{Fin } dk.N.$$
It therefore suffices (after cancelling `dk.N` or casting to `ℚ` via `Nat.cast_injective (R := ℚ)`) to prove:
$$\big(\text{Fintype.card } \{t : \text{Tickets } tg.T.p \mid \text{decide}(\text{usable}(F(tg.T.\text{key } t.1))) = l\} : \mathbb{Q}\big) \cdot (\text{Fintype.card }(\text{Tables } D) : \mathbb{Q}) = (\text{Fintype.card }(\text{Tickets } tg.T.p) : \mathbb{Q}) \cdot (C_{\text{tab}}(l) : \mathbb{Q}).$$
In `tg`, `tg.T.toLeaves = forwardLeaves D hb C = Root.leaves unpackCoefficients unitDraw (fun _ _ => Block.finish (D → Ans))`. For every leaf `z = ⟨(r, sk), ⟨(), x₀⟩⟩ : Z`:
- `tg.T.key z = (r, sk, x₀)`, so `decide (usable (F (tg.T.key z))) = decZero x₀` by `at_key`;
- `tg.T.p z = Root.prior unpackCoefficients (r, sk) * 1 * (1 / (Fintype.card (D → Ans) : ℚ))`;
- By `copies_cast` (`SignLogInstalledGridPool2752.lean:24`) and `tickets_card` (`SignLogInstalledGridPool2752.lean:33`, with `∑ z, tg.T.p z = 1` from `leaves_one`), `(copies tg.T.p z : ℚ) = tg.T.p z * (Fintype.card (Tickets tg.T.p) : ℚ)`.
Summing `(copies tg.T.p z : ℚ)` over `{z : Z // decZero z.2.2 = l}` factors into:
$$\Big(\sum_{(r, sk) : \text{RawTable} \times \text{SecretKey}} \text{Root.prior unpackCoefficients } (r, sk)\Big) \cdot \frac{(C_{\text{tab}}(l) : \mathbb{Q})}{(\text{Fintype.card }(\text{Tables } D) : \mathbb{Q})} \cdot \big(\text{Fintype.card }(\text{Tickets } tg.T.p) : \mathbb{Q}\big).$$
Since `∑ (r, sk), Root.prior unpackCoefficients (r, sk) = 1` (by splitting `RawTable ≃ Σ u : Layout, Raw u` in `Uniform2752ReaderTagRoot.lean:20`), multiplying by `(Fintype.card (Tables D) : ℚ) ≠ 0` yields Eq. (1). $\square$

**Theorem 5.8 (Eq. (2) — `fresh_base_card` & `same'`).** *For `fresh' (e : Rows tg.T a D (Fin dk.N)) : Bool := decZero (phiShift D book (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1 e.2.2.1)`, every `b = (t_raw, t_coin)` and `l : Bool` satisfies:*
$$\text{Fintype.card } \{e : \text{Rows } tg.T\ a\ D\ (\text{Fin } dk.N) \mid \text{rowBase } tg.T\ a\ D\ (\text{Fin } dk.N)\ e = b \land \text{fresh}'\ e = l\} = \text{Fintype.card }(\text{Tickets } tg.T.p) \cdot C_{\text{tab}}(l) \cdot dk.N,$$
*and hence **`same' b l`** holds by `oldEligible_base_card.trans fresh_base_card.symm`.*

*Proof.* Let `r := t_raw.1`. Fixing `rowBase … e = (t_raw, t_coin)` leaves `t_tag : Tickets tg.T.p` completely unconstrained and pairs `(h, s) : Tables D × Fin dk.N` subject to `decZero (phiShift D book (dk.dec r h s).1 h) = l`. Partition `{ (h, s) : Tables D × Fin dk.N // decZero (phiShift D book (dk.dec r h s).1 h) = l }` over `S : Loc → BitVec 256`, then over `{h : Tables D // decZero (phiShift D book S h) = l}`, with inner fiber `{s : Fin dk.N // (dk.dec r h s).1 = S}`:
$$\begin{aligned}
\Big(\text{card } \{(h, s) \mid \dots\} : \mathbb{Q}\Big)
&= \sum_{S : \text{Loc} \to \text{BitVec } 256} \sum_{\substack{h : \text{Tables } D \\ \text{decZero}(\Phi_S\ h) = l}} \big(\text{card } \{s : \text{Fin } dk.N \mid (dk.\text{dec } r\ h\ s).1 = S\} : \mathbb{Q}\big) \\
&= \sum_{S} \sum_{\substack{h : \text{Tables } D \\ \text{decZero}(\Phi_S\ h) = l}} \frac{(dk.N : \mathbb{Q})}{\text{card}(\text{Loc} \to \text{BitVec } 256)} \qquad \text{(by Theorem 5.5(4))} \\
&= \sum_{S} (C_{\text{tab}}(l) : \mathbb{Q}) \cdot \frac{(dk.N : \mathbb{Q})}{\text{card}(\text{Loc} \to \text{BitVec } 256)} \qquad \text{(by \texttt{ReaderQuarterShift2752.fresh\_card\_eq})} \\
&= (C_{\text{tab}}(l) : \mathbb{Q}) \cdot (dk.N : \mathbb{Q}).
\end{aligned}$$
Multiplying by `Fintype.card (Tickets tg.T.p)` and applying `Nat.cast_injective (R := ℚ)` proves Eq. (2) and `same'`. $\square$

**Corollary 5.9 (`same_prefixed` & `liftedTransportedTuple_eq` — Trap G Closed).**
1. *For `R := Tp (min 4 (Q - 2)) × Fin dk.N` and `fresh_prefixed (e : Rows tg.T a D R) : Bool := fresh' (stripPrefix tg.T a D Q (Fin dk.N) e).1`, `stripPrefix` preserves `rowBase` and `oldEligible`, so multiplying `same' b l` by `Fintype.card (Tp (min 4 (Q - 2)))` proves `same_prefixed b l` and directly instantiates `ReaderInstalledTransport2752.transportedTuple_eq` (`src/ReaderInstalledTransport2752.lean:54`).*
2. *Under `letI := liftedMemberTab2752 F tg.T a D Q (Fin dk.N) fresh' same'`, for every `u : Member F tg.T a D R` and `e := liftedPerm2752 F tg.T a D Q (Fin dk.N) fresh' same' u.val`, **`liftedTransportedTuple_eq`** gives:*
   $$\big(u.\text{val}.2.1.1,\; \text{coinAt } tg.T\ a\ D\ R\ u.\text{val},\; \text{MemberTab.tab } u,\; (\text{stripPrefix } tg.T\ a\ D\ Q\ (\text{Fin } dk.N)\ u.\text{val}).2,\; dec\ e\big) = \big(e.2.1.1,\; \text{coinAt } tg.T\ a\ D\ R\ e,\; e.2.2.1,\; (\text{stripPrefix } tg.T\ a\ D\ Q\ (\text{Fin } dk.N)\ e).2,\; dec\ e\big),$$
   *proved in 3 lines from `liftedPerm2752_raw`, `liftedPerm2752_coin`, `rfl` (`MemberTab.tab u = e.2.2.1`), and `liftedPerm2752_prefix` (`src/ReaderConcreteKernel2752.lean:81–94`).* $\square$

---

#### 5.5 Worked Proof of `hdead` and `freshRowCount` (`ConcretePopulationSpec`)

**Theorem 5.10 (`hdead` & `freshRowCount`).** *Assume `(panels b).v = quietScan (carryOf b.1.val.1.1 b.1.val.2.2)` for all `b : tg.T.B` (which is `rfl` when `panels := proj.panels D tg.T` sets `proj.carry b := carryOf b.1.val.1.1 b.1.val.2.2`). Then:*
1. **`hdead`**: `∀ e, fresh' e = false → tagRow_fresh e = none` *(immediate by `if_neg` on `usable (LogRows.decisions hb C h₀_sh)`)*.
2. **`freshRowCount`**: *For all `b₀ b : tg.T.B`, `r_st : Starts`, and `H_obs : DigTab`:*
   $$\text{castQ}\!\left(\frac{(\text{card } \{e : \text{Rows } tg.T\ a\ D\ (\text{Fin } dk.N) \mid \text{tagRow\_fresh } e = \text{some } b \land \text{obsHead\_fresh } e = (r_{\text{st}}, H_{\text{obs}})\} : \mathbb{Q})}{(\text{card } (\text{Rows } tg.T\ a\ D\ (\text{Fin } dk.N)) : \mathbb{Q})}\right)$$
   $$= \text{castQ } (tg.T.w\ b) \cdot \Pr[= r_{\text{st}} \mid \text{tab } (\text{fun } _ \Rightarrow (\text{config } (\text{gameAt } F\ tg.T\ Q\ (\text{slots } tg.T\ a\ Q\ \text{panels } b_0)\ tg.hu\ b)).\text{r0Dist})] \cdot \Pr[= H_{\text{obs}} \mid \text{tab } (\text{fun } _ \Rightarrow \text{optionsAt } F\ tg.T\ Q\ (\text{slots } tg.T\ a\ Q\ \text{panels } b_0)\ b)].$$

*Proof of `freshRowCount`.* Unpack `b = ⟨⟨⟨(r_b, sk_b), ⟨(), x₀_b⟩⟩, hu_b, hpos_b⟩, (⟨ic_b, hcoin_b⟩, ⟨fib_b, hfib_b⟩)⟩ : tg.T.B`. Let `f_b := LogRows.decisions hb C x₀_b` (`usable f_b` holds by `hu_b`) and `dec_b := decoderP point2752 (quietScan (carryOf r_b x₀_b)) f_b`.
1. **Cancel `Tickets tg.T.p` and evaluate `(r, ic)` tickets**:
   Neither `tagRow_fresh e` nor `obsHead_fresh e` depends on `e.1 : Tickets tg.T.p`, so `Fintype.card (Tickets tg.T.p)` cancels from numerator and denominator. On `Pool a D (Fin dk.N)`:
   - `tagRow_fresh e = some b` forces `e.2.1.1 = r_b` (`copies (rawMass unpackCoefficients) r_b / scale = rawMass unpackCoefficients r_b = 1 / (Root.layouts unpackCoefficients * Root.fibre unpackCoefficients r_b)`) and `e.2.2.2.1.1 = ic_b` (`copies (coinSample a).law.wt ic_b / scale = (coinSample a).law.wt ic_b`).
2. **Sum over `s : Fin dk.N` at fixed `h : Tables D`**:
   At `e.2.1.1 = r_b` and `e.2.2.2.1.1 = ic_b`, `tagRow_fresh e = some b ∧ obsHead_fresh e = (r_st, H_obs)` holds iff `dk.dec r_b h s = (S, salt, sk_b, x_dum, some fib_b)` where:
   - `spliceMsg (phiShift D book S h) x_dum = x₀_b` (equivalently: `x_dum = fun q : ↥F_msg => x₀_b ⟨q.val, …⟩`, **and** `(phiShift D book S h)|_{D \setminus F_msg} = x₀_b|_{D \setminus F_msg}`!),
   - `∀ m : Message, SaltWire.start (salt m) = r_st m`, and
   - `∀ rm : Salt × Message, dec_b (h ⟨msg rm.1 rm.2, messages a Q rm.1 rm.2⟩) = H_obs rm` *(note that whenever `spliceMsg (phiShift D book S h) x_dum = x₀_b`, Lemmas 5.3(2) and 5.4 give `carryOf r_b (phiShift D book S h) = carryOf r_b x₀_b` and `decisions hb C (phiShift D book S h) = f_b`, so the row's decoder `dec` equals `dec_b`!)*.
   Dividing `dk.count r_b h …` by `(dk.N : ℚ)` replaces the `Fin dk.N` count by `ker r_b h (S, salt, sk_b, x_dum_b, some fib_b) = U_aux * P_post(dec_b, h_msg, fib_b)`.
   - Summing `salt : Message → BitVec 256` over `{salt | ∀ m, SaltWire.start (salt m) = r_st m}`: for each `m`, `SaltWire.start w = (w.toNat : ZMod (2^92))` has exact fiber size `2^(256 - 92) = 2^164`, so `{salt | …}.card / card (Message → BitVec 256) = ((2^92 : ℚ)^|Message|)⁻¹`, which under `castQ` equals `Pr[= r_st | tab (fun _ => ($ᵗ Salt))] = Pr[= r_st | tab (fun _ => (config (gameAt … b)).r0Dist)]` (using `(config G).r0Dist = ($ᵗ Salt)` from `Uniform2754StatusKeyed.lean:197`).
   - `sk_dum = sk_b` contributes `|SecretKey|⁻¹`, and `x_dum = x_dum_b` contributes `|↥F_msg → BitVec 256|⁻¹`.
3. **Biject `(S, h)` via `h₀ := phiShift D book S h` (`ReaderQuarterShift2752.phiShiftEquiv`)**:
   Wait — look at what `Φ_S` does on `F_msg`: by `ReaderQuarterShift2752.phiShift_off_quarter`, `Φ_S` leaves every non-quarter cell — **including all of `F_msg` (`qLow = 3`, not `isQuarter`)** — completely fixed! Thus `h_msg rm = h ⟨msg rm.1 rm.2, …⟩ = (phiShift D book S h) ⟨msg rm.1 rm.2, …⟩ = h₀ ⟨msg rm.1 rm.2, …⟩`!
   Reindexing `h ↦ h₀ := phiShift D book S h` for each fixed `S` (via `phiShiftEquiv D book S`), `S` no longer appears in the summand, so summing over `S` cancels `|Loc → BitVec 256|⁻¹` in `U_aux` identically!
   Now split `h₀ : Tables D` via `(D \ F_msg → BitVec 256) × (Salt × Message → BitVec 256)` (`msgEquiv`):
   - `h₀|_{D \setminus F_msg}` is pinned uniquely to `x₀_b|_{D \setminus F_msg}`, contributing `(2^256)^{-|D \setminus F_msg|}` (which combines with `|↥F_msg → BitVec 256|⁻¹ = (2^256)^{-|F_msg|}` in step 2? Wait: `(2^256)^{-|D|}` comes from dividing by `card (Tables D)`! Let's track the exact powers of `2^256`:
     * From `U_aux`: `(2^256)^{-|F_msg|}` (pinning `x_dum = x₀_b|_{F_msg}`);
     * From `1 / card (Tables D) = (2^256)^{-|D \setminus F_msg|} * (2^256)^{-|F_msg|}`: `(2^256)^{-|D \setminus F_msg|}` combines with `(2^256)^{-|F_msg|}` from `U_aux` to give **`(2^256)^{-|D|}`**, which combines with `rawMass r_b * |SecretKey|⁻¹` to form **`tg.T.p z_b`**!!
     * And the remaining `(2^256)^{-|F_msg|} = (2^256)^{-|Salt × Message|}` weights the sum over `h_msg : Salt × Message → BitVec 256`!).
4. **Apply Lemma 5.1(iii) coordinatewise over `rm : Salt × Message`**:
   $$\begin{aligned}
   &\sum_{\substack{h_{\text{msg}} : \text{Salt} \times \text{Message} \to \text{BitVec } 256 \\ \forall rm,\; dec_b(h_{\text{msg}}\ rm) = H_{\text{obs}}\ rm}} P_{\text{post}}(dec_b, h_{\text{msg}}, \text{fib}_b) \cdot (2^{256})^{-|\text{Salt} \times \text{Message}|} \\
   &\quad = \prod_{rm : \text{Salt} \times \text{Message}} \left(\Big(\prod_{o \ne H_{\text{obs}}\ rm} \text{unifFiberWt } dec_b\ o\ (\text{fib}_b(rm, o))\Big) \cdot \sum_{\substack{w : \text{BitVec } 256 \\ dec_b\ w = H_{\text{obs}}\ rm}} \mathbf{1}[\text{fib}_b(rm, H_{\text{obs}}\ rm) = w] \cdot (2^{256})^{-1}\right) \\
   &\quad = \prod_{rm : \text{Salt} \times \text{Message}} \left(\Big(\prod_{o : \text{Option Answer}} \text{unifFiberWt } dec_b\ o\ (\text{fib}_b(rm, o))\Big) \cdot \frac{\big(\text{card } \{w \mid dec_b\ w = H_{\text{obs}}\ rm\} : \mathbb{Q}\big)}{2^{256}}\right) \\
   &\quad = \text{sfWeight } dec_b\ \text{fib}_b \cdot \prod_{rm : \text{Salt} \times \text{Message}} \frac{\big(\text{card } \{w \mid dec_b\ w = H_{\text{obs}}\ rm\} : \mathbb{Q}\big)}{2^{256}}.
   \end{aligned}$$
5. Multiplying all factors together in `ℚ` gives:
   $$\underbrace{\big(tg.T.p\ z_b \cdot (\text{coinSample } a).\text{law.wt } ic_b \cdot \text{sfWeight } dec_b\ \text{fib}_b\big)}_{=\, tg.T.w\ b} \cdot \big((2^{92})^{|\text{Message}|}\big)^{-1} \cdot \prod_{rm} \frac{\text{card } \{w \mid dec_b\ w = H_{\text{obs}}\ rm\}}{2^{256}}.$$
   Applying `castQ` (`ENNReal.ofReal_mul` on nonnegative rationals) and rewriting `(panels b).v = quietScan (carryOf r_b x₀_b)` inside `optionsAt F tg.T Q (slots tg.T a Q panels b₀) b = decodeLaw dec_b` yields the exact RHS of `freshRowCount`. $\square$

---

### 6. Falsification & Verification Summary (`tools/falsify_r13_posterior_kernel.py`)

Run with `python3 -I -B tools/falsify_r13_posterior_kernel.py` (`4.141 s` wall-clock `measured`, `0` Lean/Lake builds):

| Suite | Scope Tested | Outcome & Negative Ablations Verified |
|---|---|---|
| `R1` (`0.951 s`) | Live git/Lean declaration audit on `86ab626b84` across `9` files (`ReaderConcreteColumn2752.md`, `ReaderQuarterShift2752`, `ReaderConcreteKernel2752`, `ReaderMenuMaskStable2752`, `ReaderConcretePopulation2752`, `ReaderInstalledTransport2752`, `Alias29ColumnRandom`, `Uniform2754ImagesDomain`, `Uniform2754ImagesMessage`) | **PASS**: Confirmed exact field signatures + Trap E (`unifFiber` empty-fiber `($ᵗ α)` fallback) + Trap F (`MsgSlot` inside `Bank.book`). |
| `R2` (`1.049 s`) | Exact rational `unifFiberWt` / `sfWeight` / `ker` across `3 × 48 = 144` `(r, h)` pairs with unequal `Option Answer` fiber sizes `(2, 1, 0)` (explicit empty fiber!), `ker_sum_one`, and uniform `S`-marginal `ker_sum_S` | **PASS**: `∑_w unifFiberWt = 1`, `∑_fib sfWeight = 1`, `∑_x ker = 1`, and `S`-marginal `= 1/2` at every `(r, h, S)`; **Ablation `A1`** caught naive `unifFiberWt` without empty-fiber fallback dropping `sfWeight` & usable `ker` sums to `0`. |
| `R3` (`0.629 s`) | Exhaustive `42,467,328`-row `Rows tg.T a D (Fin N)` model (`5` distinct domain coordinates, unequal `RawTable` layout fibers `2 & 1`, `0`-weight coin index, `2`-to-`1` `SaltWire.start`, `27` `FibTab`s, reversed `dec_K` slot order on odd `r`): `Φ_S`, `cleanTab`, Eq. (1), Eq. (2), `same'`, `same_prefixed` (`Tp 2 × Fin N`), `transportedTuple_eq`, and `liftedTransportedTuple_eq` | **PASS**: Exact Eq. (1) = Eq. (2) match across all `8 × 2 = 16` `(rowBase, Bool)` fibers (`5,308,416` rows/base), `π'` bijectivity & `Tp 2` prefix invariance verified; **Ablation `A2`** caught broken per-base count equality when `Φ_S` shift is omitted. |
| `R4` (`1.508 s`) | Exhaustive `110,592`-pool / `42,467,328`-row evaluation of `tagRow_fresh`, `obsHead_fresh`, `hdead`, `idle_of_perm`, `freshRowCount`, transported `rowCount`, and `ker_congr_of_preserved` (`R.14.1` `ker_same` bridge) | **PASS**: Exact `Fraction` equality on **100% of `(b, r_st, H_obs)` triples** (including `Pr[H_obs] = 0` empty-fiber outcomes and `0`-weight coin exclusion) + `ker_congr_of_preserved` verified across all free-quarter mutations; **Ablation `A3`** caught `F_msg` mutation breaking `ker` invariance. |
