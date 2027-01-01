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
