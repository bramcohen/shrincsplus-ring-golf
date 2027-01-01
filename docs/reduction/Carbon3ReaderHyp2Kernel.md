# Concrete Posterior-Kernel & `MenuSource` Row Instantiation (`RemainingReaderHypotheses` (2), Census `1.1.1.13.1–2`)

Target baselines:
- `origin/bramcohen/neon-2-reader-456` @ `e6fcacf71b` (`Uniform2752ReaderInputs2752`, `N1–N7`, `Bridges 1–6`, `M1–M5`)
- `origin/bramcohen/astra-w22-nonce` @ `90e738c019` (`Uniform2752NoncePoolFields.poolInput`, `PoolReadout.poolReadout`, `PoolComplete.{completePopulation, roomOfColumn}`, `TopPopulation.scannedPopulation`)
- `origin/bramcohen/astra-w23-physical-uniform` @ `2e6279743a` (`Uniform2752NonceDirectCache.{DirectData, pinnedRow, directSource, directRows}`, `7,222 B` measured)

---

## Stage 1 — Approach, Traps Caught, Exact Lean Interfaces, and Cost Estimates

### 1. Exact Scope Discharged in `Uniform2752ReaderInputs2752.RemainingReaderHypotheses`

On `e6fcacf71b:src/Uniform2752ReaderInputs2752.lean`, `RemainingReaderHypotheses a Q D hb sel leaf K V R'` (`D := PopulationScope.domain a Q`, `hb := PopulationScope.bank a Q`) requires instantiating the abstract `N3` (`ReaderKernelMatch2752`), `N4` (`SignLogInstalledGridTransport2752`), `N5b` (`ReaderInstalledTransport2752`), and `N7` (`ReaderSourceObservation2752`) machinery on concrete 2,752-byte `MenuSource` / `directSource` rows to close:
1. Concrete selector `sel`, panel builder `leaf : tg.T.B → ReaderLeaf`, and decoder index `R' := Fin N` (`hRows`, `neSpace`);
2. Concrete posterior rational kernel `K` on `(rowBase = (raw_ticket, coin_ticket), h_phys : Tables D)` decoding `(S, salt, sk_dum, x_msg_dum, fib_or_none)` with **Eqs. (1)–(2)** (`same` for `matchedPerm2752` on `Rows tg.T a D R'`) and **`rowCount`** (exact joint `(tagRow, obsHead)` empirical count on `Rows tg.T a D R'`);
3. Concrete `MenuSource` / `DirectCache.directSource` template `P`, `Usable := (installedDraw …).usable`, **`count`** (`SignedRow.unusableMass`, Census `1.1.1.13.1`), **`liveCount` stability** from `N2` (`ReaderFocusedFoot2752`) feeding `columnOfCounts` + `matchedRoom2752` (`SignedRow.Room` → `poolReadout` + **`transfer`**, Census `1.1.1.13.2`, `1.1.1.14`).

---

### 2. Five Concrete Coupling Traps Caught Before Coding (and How the Design Solves Each)

1. **Trap A — Lifting `π'` Across `stripPrefix` Without Scrambling `gridPrefix` (`Tp (min 4 (Q - 2))`) or Breaking `idle`**:
   - In `N7` (`ReaderSourceObservation2752.lean:51–98`), `P` lives on `E := Rows tg.T a D (Tp (min 4 (Q - 2)) × R')`, while `gridRow ω : Rows tg.T a D R'` and `gridPrefix ω : Tp (min 4 (Q - 2))` split `R` via `stripPrefix`, and `rowCount` counts `Rows tg.T a D R'`.
   - Calling `matchedPerm2752` directly on `E` would let `Fintype.equivOfCardEq` mix `Tp 4` across `(h, s)` fibers (`H2.3` falsifies prefix-scrambling `match_rows`!).
   - **Fix**: Build `π' := matchedPerm2752 F tg.T a D R' fresh' same'` on **`E' := Rows tg.T a D R'`** and lift via `π := stripPrefix.symm ∘ (π' × Equiv.refl _) ∘ stripPrefix`. Define **`tagRow := tagRow_fresh ∘ π'`** and **`obsHead := obsHead_fresh ∘ π'`**: `gridPrefix` stays independent, `rowCount` reindexes by `π'`, and `¬ Usable ω ⟹ tagRow (gridRow ω) = none` (**`idle` holds automatically**; `H2.3` catches `17,280` `idle` violations if `∘ π'` is omitted!).

2. **Trap B — Keeping `N1` (`ReaderForwardLeaves2752`) & `Uniform2752ReaderInputs2752` `0`-Edit While Varying `(r, H)` at Fixed `b : tg.T.B`**:
   - On `e6fcacf71b`, `N1` defines `forwardLeaves D hb C := forwardLeavesOf D unitDraw (fun _ _ => Block.finish (D → Ans))`, so `z : Z` is `(raw_idx, sk_dum, (), x₀ : D → Ans)` (`L.p z = rawMass r · 2⁻²⁵⁶ · (2⁻²⁵⁶)^{|D|}`).
   - Because `F(raw, sk, x₀) = decisions hb paidFocusedCalls x₀` (`ReaderMeasureMask2752.at_key`) reads only `Bank.book` (disjoint from low-byte-`3` `F_msg := univ.image msg ⊆ D`, `ReaderInstalledMessage2752.msg_low`), setting **`sel l := prodDraw (coinPosDraw a) (sfDraw dec_l)`** puts `(ic, fib)` into `b : tg.T.B` while `K` samples `(sk_dum, x_msg_dum)` uniformly and reads `H_obs := rawH dec_l (h_phys|_{F_msg})` directly from `h_phys|_{F_msg}`. By `Uniform2752ReaderDecodedRows.decoded_rows`, summing `h_phys|_{F_msg}` against the conditional `SF` fiber kernel yields `Pr_{SF}[fib] · Pr_{ST}[H_obs]`, giving exact `rowCount` with `0` edits to `N1`, `N7`, or `Uniform2752ReaderInputs2752`!

3. **Trap C — Quarter-Base Zero Shift Between `paidFocusedCalls` (`zeroMenu = (0, 0)`) and Physical `Menu.Q` (`Z_p = ordinaryZeros S h p`)**:
   - `paidFocusedCalls` (`ReaderFocusedPrepared2752:62`) tests `ownerExitOne` at zero-base quarter addresses `packets p (0, 0) j`, whereas physical `Menu.ordinary S h` (`ReaderInstalledOrdinary2752:62`) hashes deep seed `S` down to `Z_p(S, mask h)` and reads `packets p Z_p j`.
   - **Fix**: `Φ_S : Equiv.Perm (Tables D)` swapping `tupleCells p (0, 0) j ↔ tupleCells p (Z_p(S, mask h)) j` at each `(p, j : Nonces p)` is an exact involution fixing `mask h` (and hence `Z_p`), upper trees, `request`, `Salt`, and `F_msg` (`H2.2` catches `432` mismatches when `Φ_S` is omitted!). Bijectivity of `Φ_S` makes Eqs. (1)–(2) (`same'`) an immediate cardinality identity.

4. **Trap D — `decode_kernel` Per-Table `Fin N` Slot Re-Indexing & `F_msg ∩ A = ∅` in `K3` (`liveCount` Stability)**:
   - Because `decode_kernel` (`ReaderKernelMatch2752:47`) uses `Fintype.equivOfCardEq` separately at each `(b_k, h)`, keeping the raw index `s : Fin N` literally identical when replacing `h` by `h' = overlay A h z` need not decode to the same `(S, salt)`!
   - **Fix**: By `ReaderInstalledMessage2752:51` (`msg_low = 3 ⟹ q ∉ N0 G.Δ (N1 G.fams)`), **`F_msg ∩ A = ∅`** (`h'|_{F_msg} = h|_{F_msg}`). Together with `labels_eq` (`U S h' = U S h`) and `N2` (`decisions hb C (Φ_S h') = decisions hb C (Φ_S h)` and `TopReplay.normalized` fixed), **`K b_k h' x = K b_k h x` for every `x`**, so `decode_kernel`'s fiber-count equation `card {s // dec_K b_k h' s = x} = N · K b_k h' x = N · K b_k h x = card {s // dec_K b_k h s = x}` gives an explicit fiber bijection `{s // dec_K b_k h s = x} ≃ {s' // dec_K b_k h' s' = x}` preserving `(S, salt)` (`H2.4` verifies `liveCount` invariance even under an adversarially reversed per-table `dec_K` slot ordering!).

5. **Trap E — `DirectCache.lean` Dependency Trimming (`7,132 B` Saved on `AtDraw`)**:
   - `2e6279743a:src/Uniform2752NonceDirectCache.lean` (`7,222 B` `measured`, single `.val.2.2.1` at line `139`) only imports `Uniform2752NonceAtDraw` (`7,132 B` `measured`) for its last 20-line wrapper `directPopulation`. Since `e6fcacf71b` already has `Uniform2752NonceDirectGate`, `ReaderAllowance.inputs`, and `Bridges 1–6`, porting lines `1–145` of `DirectCache` (`DirectData`, `pinnedRow`, `directSource`, `directRows`, `directFixed`, `directOptional`, `directScan`, `directRaw`, `DirectAgreement`, `directCache`) onto `Uniform2752NonceTopInstalled` + `[MemberTab]` at line `139` avoids importing `AtDraw` completely (**saving `7,132 B` `measured`**!).

---

### 3. Minimal Lean Module Plan & Cost Estimates (`K0–K4`)

| Module | Role / Discharged `RemainingReaderHypotheses` Fields | Source Bytes | Linux VM Check Time |
|---|---|---|---|
| `K0`: `src/Uniform2752NonceDirectCache.lean` *(trimmed port of `2e6279743a` lines `1–145` + `[MemberTab]` at line `139`, omitting `AtDraw`)* | `DirectData`, `pinnedRow`, `directSource`, `directRows`, `directFixed`, `directScan`, `directCache` | `5,400–6,200 B` (`estimated`, trimmed from `7,222 B` `measured`; saves `7,132 B` `measured` `AtDraw`) | `8–15 s` (`estimated`) |
| `K1`: `src/ReaderQuarterShift2752.lean` *(new)* | `Z_p`, `Φ_S : Equiv.Perm (Tables D)` (`Φ_S_involutive`, `Φ_S_mask`, `Φ_S_msg`, `fresh_card_eq` proving Eqs. (1)–(2) `same'`) | `4,600–6,400 B` (`estimated`) | `8–16 s` (`estimated`) |
| `K2`: `src/ReaderConcreteKernel2752.lean` *(new)* | Concrete `sel` (`coinPosDraw × sfDraw`), `K`, `decode_kernel` `R' := Fin N`, `stripPrefix`-lifted `π`, `tagRow`, `obsHead`, **`rowCount`**, **`idle`** (`1.1.1.13.2`) | `6,200–8,600 B` (`estimated`) | `12–24 s` (`estimated`) |
| `K3`: `src/ReaderMenuMaskStable2752.lean` *(new)* | `physical` `(raw, S, salt)` `allRows`, `F_msg ∩ A = ∅` + `K b_k h' x = K b_k h x` slot-fiber bijection, 7-layer `liveCount` stability (`labels_eq` + `Φ_S` + `N2`), `columnOfCounts`, `matchedRoom2752` → `SignedRow.Room` | `6,400–8,800 B` (`estimated`) | `12–25 s` (`estimated`) |
| `K4`: `src/ReaderConcretePopulation2752.lean` *(new)* | Instantiates `matchedMemberTab2752` (`N5b`), `SignedRow.unusableMass` (**`count`**, `1.1.1.13.1`), `poolReadout` + `Draw.physical_transfer` (**`transfer`**, `1.1.1.14`), and packages `P, Usable, count, transfer, tagRow, obsHead, rowCount, idle` into `Uniform2752ReaderInputs2752` | `4,800–6,800 B` (`estimated`) | `10–20 s` (`estimated`) |

- **Total module delta**: `+5` `.lean` files (`estimated`; `0` edits to `N1–N7` and `0` signature edits to `Uniform2752ReaderInputs2752`).
- **Total source-byte cost**: `27,400–36,800 B` (`estimated`; saves `7,132 B` `measured` by omitting `AtDraw` + `8,000–14,000 B` `estimated` by keeping `N1`/`N7`/`Inputs` untouched).
- **Total incremental Linux VM check time**: `50–100 s` (`estimated`; Wave 1 parallel: `K0, K1, K2`; Wave 2: `K3`; Wave 3: `K4`).

---

## Stage 2 — Worked Paper Proof, Turnkey Lean Blueprint, and Falsification Suite

### 1. Worked Mathematical Proof

Fix `a : Adversary SignerLog.sub.sizes`, `Q : ℕ` (`380724 ≤ Q`), `D := PopulationScope.domain a Q`, `hb := PopulationScope.bank a Q : Bank.book ⊆ D`, `C := paidFocusedCalls (D := D) hb`, and `F := productFail (L2752 D) (W2752 (Ut₀ C) (Us₀ C) (Ub₀ C) (Uo₀ C))`. By `ReaderMeasureMask2752.at_key`, `F (raw, sk, x) = LogRows.decisions hb C x` for all `(raw, sk, x)`.

#### 1.1 Deep-Zero Quarter-Base Involution `Φ_S` and Proof of Eqs. (1)–(2) (`same'`) (`K1`)

1. **Disjointness of `Z_p` reads from `isQuarter`**:
   For `S : Loc → BitVec 256` and `h : Tables D`, define `h_mask : Hash := extend D ∅ (ReaderPMQuarter2752.mask h)` (which zeroes `{q ∈ D | ∃ r, isQuarter r ∧ ringQuery r = q}`) and for each `p : P`, `i : Sites p`:
   $$Z_p(S, h)\ i := \big(U\ S\ h_{\text{mask}}\ (\text{locator (widen (packed } p\text{)) (siteIndex } p\ i\text{)}).1,\; U\ S\ h_{\text{mask}}\ (\dots).2\big).$$
   Every query `Installed.packet u l = deepQuery (l, operands u l)` read by `U` (`ReaderInstalledDeep2752:47`) has low byte `0` (`deep_low`) with `row ∈ {2..45}`, whereas every `isQuarter r` query has `ringQuery` low byte `0` on `row = 1, deg = 7` (disjoint from `deepAt`, `Physical.no_decode`). Hence `U S (extend D ∅ h) = U S h_mask` by `ReaderInstalledDeep2752.labels_eq`, and `Z_p(S, h)` depends **only** on `S` and `ReaderPMQuarter2752.mask h`.

2. **Construction and properties of `Φ_S : Equiv.Perm (Tables D)`**:
   By `Bank.included`, `book : ∀ r, isQuarter r → ringQuery r ∈ D` holds via `hb`. For each `p : P` and `j = (i, ν) : Nonces p`, set:
   $$q_0(p, j) := \text{tupleCells } book\ p\ (\text{zeroMenu } p)\ j \in {↥D}, \qquad q_S(h, p, j) := \text{tupleCells } book\ p\ (Z_p(S, h))\ j \in {↥D}.$$
   By `ring_inj` and `(packed_inj, siteIndex_inj, Fin.ext)`, `ringQuery (quarter pos site nonce op₁ op₂)` determines `(p, i, ν, op₁, op₂)` uniquely. Thus for fixed `(S, mask h)`, the family of sets `\{\{q_0(p, j), q_S(h, p, j)\}\}_{(p, j)}` is **pairwise disjoint** across all `(p, j)` and contained in `{q ∈ D | ∃ r, isQuarter r ∧ ringQuery r = q.val}`. Define `Φ_S(h) : Tables D` by:
   $$(\Phi_S\ h)\ q := \begin{cases} h\ (q_S(h, p, j)) & \text{if } q = q_0(p, j), \\ h\ (q_0(p, j)) & \text{if } q = q_S(h, p, j), \\ h\ q & \text{otherwise.} \end{cases}$$
   *(Well-defined when `q_0(p, j) = q_S(h, p, j)` since the first two branches coincide.)* Then:
   - `ReaderPMQuarter2752.mask (Φ_S h) = ReaderPMQuarter2752.mask h`, so `Z_p(S, Φ_S h) = Z_p(S, h)` and `q_S(Φ_S h, p, j) = q_S(h, p, j)`;
   - **`Φ_S (Φ_S h) = h`** (`Φ_S` is an exact involution, giving `Φ_S_equiv S : Equiv.Perm (Tables D)`);
   - `(Φ_S h) q = h q` at every non-quarter query `q ∈ D` (all upper trees, half/unary owner degrees, `Deep`, `request`, `Salt`, and `F_msg`), and `(Φ_S h) (q_0(p, j)) = h (q_S(h, p, j))` at every `(p, j)`.

3. **Proof of Eq. (1) & Eq. (2) (`same'` on `E' := Rows tg.T a D R'`)**:
   Let `decZero (h₀ : Tables D) : Bool := decide (usable (LogRows.decisions hb C (fun d => h₀ d)))`, and `C_tab(l) := Fintype.card {h₀ : Tables D // decZero h₀ = l}`. For any `S`, `(Φ_S_equiv S).subtypeEquiv` gives:
   $$\text{Fintype.card } \{h : \text{Tables } D \mid \text{decZero } (\Phi_S\ h) = l\} = C_{\text{tab}}(l) \qquad (\forall S,\; \forall l \in \{\text{false}, \text{true}\}).$$
   In `tg := tagInputs2752 D … hb C sel` (`ReaderForwardLeaves2752:150`), `Z = Root.Leaf unitDraw (fun _ _ => Block.finish (D → Ans))` factors as `RawIdx × SecretKey × Unit × (D → Ans)` with `L.p (ri, sk, (), x₀) = rawMass r · |SecretKey|⁻¹ · |Tables D|⁻¹` and `F (L.key z) = LogRows.decisions hb C x₀`. Summing `copies_cast` (`SignLogInstalledGridPool2752:24`) over `(ri, sk, (), x₀)` with `decide (usable (F (L.key z))) = l` and using `∑ r, rawMass r = 1` (`raw_one`) + `tickets_card` gives:
   $$\text{Fintype.card } \{t : \text{Tickets } tg.T.p \mid \text{decide}(\text{usable}(F(tg.T.\text{key } t.1))) = l\} \cdot \text{Fintype.card }(\text{Tables } D) = \text{Fintype.card }(\text{Tickets } tg.T.p) \cdot C_{\text{tab}}(l).$$
   Meanwhile, for the posterior decoder `dec_K : B_ker → Tables D → Fin N → X_ker` (§1.2 below), at every `(b_k, h)` and `s : Fin N`, `S := (dec_K b_k h s).1` is uniform over `S ∈ (Loc → BitVec 256)` (`|{s : Fin N | (dec_K b_k h s).1 = S}| = N / |Loc → BitVec 256|`) and `fresh' e = decZero (Φ_S e.2.2.1)`. Summing over `S` at fixed `rowBase e = b_base`:
   $$\text{Fintype.card } \{e : E' \mid \text{rowBase } e = b_{\text{base}} \land \text{fresh}'\ e = l\} = \text{Fintype.card }(\text{Tickets } tg.T.p) \cdot C_{\text{tab}}(l) \cdot N = \text{Fintype.card } \{e : E' \mid \text{rowBase } e = b_{\text{base}} \land \text{oldEligible } e = l\}. \quad \square$$

#### 1.2 Concrete Selector `sel`, Posterior Kernel `K`, `stripPrefix` Lift, `idle`, and `rowCount` (`K2`)

1. **Frame/book separation on `D`**:
   Let `F_msg := (univ : Finset (ZMod (2^92) × Message)).image (fun t => msg t.1 t.2) ⊆ D` (`PopulationScope.messages`). By `ReaderInstalledMessage2752.msg_low`, `(msg r' m).2.toNat % 256 = 3`. Every query in `Bank.book` (upper trees, `layoutDeep`, `Salt` low byte `2`, `Coef`/`request` low byte `1`, `Deep`/`Ring` low bytes `{0, 4}`) has low byte `≠ 3`, so `Bank.book ∩ F_msg = ∅`. Consequently:
   - `LogRows.decisions hb C x₀` depends **only** on `x₀|_{D \setminus F_msg}`;
   - `TopReplay.normalized raw (extend D ∅ h)` and the quiet scan carry `carryOf raw (h|_{D \setminus F_msg})` depend **only** on `(raw, h|_{D \setminus F_msg})`.

2. **Concrete `sel`, `leaf`, and `K`**:
   - At `l = ⟨z, hz⟩ : (forwardLeaves D hb C).2.2.LiveLeaf …` (`z = (ri, sk_dum, (), x₀)`), let `r := unpack_raw ri`, `f_l := LogRows.decisions hb C x₀`, `v_l := scanInputOf r (x₀|_{D \setminus F_msg})`, and `dec_l := decoderP point2752 v_l f_l`.
   - Define `coinPosDraw a : Draw` on `{ic : (coinSample a).law.I // 0 < (coinSample a).law.wt ic}` and `sfDraw dec_l : Draw` on `{fib : FibTab // 0 < sfWeight dec_l fib}` (where `sfWeight dec_l fib := ∏ k : Salt × Message, ∏ o : Option Answer, unifFiberWt dec_l o (fib (k, o))`), and set **`sel l := prodDraw (coinPosDraw a) (sfDraw dec_l)`**.
   - At `b = ⟨l, (ic, fib)⟩ : tg.T.B`, define **`leaf b : ReaderLeaf`** with `carry := v_l.t`, `coins := (coinSample a).out ic.1`, `pk := packetKeyOf r (x₀|_{D \setminus F_msg})`, and `desk` built from `(r, x₀|_{D \setminus F_msg}, fib.1)`. Notice `(slots tg.T a Q (panels D tg.T leaf) b₀ (some b)).input = v_l`, so **`optionsAt F tg.T Q … b = decodeLaw dec_l`**!
   - Define `K : (RawTable × (coinSample a).law.I) → Tables D → X_ker → ℚ` on `X_ker := (Loc → BitVec 256) × (Message → BitVec 256) × SecretKey × (F_msg → Ans) × Option FibTab` by:
     $$K\ (r, ic)\ h_{\text{phys}}\ (S, \text{salt}, sk_{\text{dum}}, x_{\text{dum}}, \text{fib?}) := U_{\text{aux}} \cdot \begin{cases} \mathbf{1}[\text{fib?} = \text{none}] & \text{if } \neg\text{usable}(f), \\ P_{\text{post}}(dec, h_{\text{phys}}|_{F_{\text{msg}}}, \text{fib}) & \text{if } \text{usable}(f) \land \text{fib?} = \text{some fib}, \\ 0 & \text{otherwise,} \end{cases}$$
     where `U_aux := (|Loc → BitVec 256| · |Message → BitVec 256| · |SecretKey| · |F_msg → Ans|)⁻¹`, `h₀_sh := Φ_S h_phys`, `f := decisions hb C (fun d => h₀_sh d)`, `dec := decoderP point2752 (scanInputOf r (h₀_sh|_{D \setminus F_msg})) f`, `H_obs (r', m) := dec (h_phys (msg r' m))`, and:
     $$P_{\text{post}}(dec, h_{\text{msg}}, \text{fib}) := \prod_{(r', m)} \Big(\mathbf{1}[\text{fib}((r', m), H_{\text{obs}}(r', m)) = h_{\text{msg}}(\text{msg } r'\ m)] \cdot \prod_{o \ne H_{\text{obs}}(r', m)} \text{unifFiberWt } dec\ o\ (\text{fib}((r', m), o))\Big).$$
   - Each factor in `P_post` sums over `fib((r', m), o)` to `1`, and `U_aux` sums over `(S, salt, sk_dum, x_dum)` to `1`, so `∀ b_k h, ∑ x, K b_k h x = 1` and `0 ≤ K b_k h x`. Applying `N3` `decode_kernel` gives `N > 0` and `dec_K` with `card {s : Fin N // dec_K b_k h s = x} = N · K b_k h x`. Put **`R' := Fin N`**.

3. **Proof of `rowCount` and `idle`**:
   - Set `π' := matchedPerm2752 F tg.T a D R' fresh' same'` on `E' := Rows tg.T a D R'`, `tagRow := tagRow_fresh ∘ π'`, `obsHead := obsHead_fresh ∘ π'`.
   - **`idle`**: For `i = (ω, a', s')`, `Usable ω` is `eligible … (P.flatten (Q - 6) ω).1.1`, which depends only on `((P.flatten (Q - 6) ω).1.1).1 = (gridRow ω).1`, i.e., `oldEligible (gridRow ω) = true`. If `¬ Usable ω`, `oldEligible (gridRow ω) = false`, so `fresh' (π' (gridRow ω)) = false`, hence `tagRow (gridRow ω) = none`. Setting `fee ω a' s' := 0` and `η ω a' s' := False` when `¬ Usable ω` (and when `wt_coin = 0`, which never occurs in `Tickets wt_coin` since `copies = 0` when `wt = 0`!) proves `idle`.
   - **`rowCount`**: Fix `b = ⟨⟨z_b, hz_b⟩, (ic_b, fib_b)⟩ : tg.T.B`, `r_st : Starts`, and `H_obs : DigTab`, with `z_b = (ri_b, sk_b, (), x₀_b)`. Reindexing `E'` by `π'` replaces `(tagRow, obsHead)` by `(tagRow_fresh, obsHead_fresh)`. Factor `E' = Tickets tg.T.p × Tickets rawMass × Tables D × Tickets wt_coin × Fin N`:
     * `Tickets tg.T.p` is unconstrained (`card / card = 1`);
     * `Tickets rawMass` contributes `rawMass r_b` (summed over `ri` decoding to `z_b`'s raw index, giving `1 / fibre / layouts` of `z_b`);
     * `Tickets wt_coin` contributes `(coinSample a).law.wt ic_b.1`;
     * In `Fin N` (`1/N` times `N · K = K`):
       - `sk_dum = sk_b` contributes `|SecretKey|⁻¹ = 2⁻²⁵⁶`;
       - `x_dum = x₀_b|_{F_msg}` contributes `|F_msg → Ans|⁻¹ = (2⁻²⁵⁶)^{|F_msg|}`;
       - `starts salt = r_st`: for each `m : Message`, `SaltWire.start (w : BitVec 256) = (w.toNat % 2^92 : ZMod (2^92))` has exact fiber size `2^{256 - 92} = 2^{164}`, so `|{salt | starts salt = r_st}| / |Message → BitVec 256| = (2⁻⁹²)^{|Message|}`, whose `castQ` equals `Pr[= r_st | tab (fun _ => (config g).r0Dist)]`;
       - For each fixed `S : Loc → BitVec 256`, apply `(Φ_S_equiv S)` to `h_phys`, splitting `h₀_sh = Φ_S h_phys` into `(h₀_nonmsg : (D \setminus F_msg) → Ans, h_msg : F_msg → Ans)` (using `(Φ_S h_phys)|_{F_msg} = h_phys|_{F_msg}`!):
         * `h₀_nonmsg = x₀_b|_{D \setminus F_msg}` contributes `(2⁻²⁵⁶)^{|D \setminus F_msg|}`;
         * Summing `S` over `Loc → BitVec 256` against `|Loc → BitVec 256|⁻¹` contributes `1`;
         * Summing `h_msg` over `F_msg → Ans` against `(2⁻²⁵⁶)^{|F_msg|} · 1[rawH dec_l h_msg = H_obs] · P_post(dec_l, h_msg, fib_b.1)`: at each `(r', m)` with `o := H_obs (r', m)`, if `c(o) := |{w | dec_l w = o}| = 0` both sides vanish (`0 = Pr_{ST}[H_obs]`); if `c(o) > 0`, `h_msg(msg r' m)` is uniquely pinned to `fib_b.1 ((r', m), o) ∈ {w | dec_l w = o}`, contributing `2⁻²⁵⁶ = (c(o) / 2²⁵⁶) · (1 / c(o)) = Pr[decodeLaw dec_l = o] · unifFiberWt dec_l o (fib_b.1 ((r', m), o))`! Multiplying over `(r', m)` gives:
           $$\text{sfWeight } dec_l\ fib_b.1 \cdot \prod_{(r', m)} \Pr[= H_{\text{obs}}(r', m) \mid \text{decodeLaw } dec_l].$$
     * Multiplying all factors yields `(L.p z_b · (wt_coin ic_b.1 · sfWeight dec_l fib_b.1)) = tg.T.w b`, times `Pr[= r_st | tab r0Dist] · Pr[= H_obs | tab (optionsAt … b)]` after `castQ`! $\square$

#### 1.3 7-Layer `liveCount` Stability, `columnOfCounts`, and `matchedRoom2752` on `directRows` (`K3–K4`)

Let `Q_fresh` be the pre-transport `Template` on `E := Rows tg.T a D (Tp (min 4 (Q - 2)) × Fin N)` with `live_fresh e := (fresh' (stripPrefix e).1 = true)`, built from `compiled (directRows d_fresh hb) Q` at `g_e := extend D ∅ e.2.2.1`, seed `S_e`, salt `salt_e`, and `physical i j e : Tables D := fun q => ((rs_fresh_ord e).installedGate D (key i j) (sites (key i j)) e.2.1.1 S_e salt_e).T q.val`.
1. **`fixed`**: Pointwise `rfl` from `Q_fresh.gate u i j` definition.
2. **`allRows`**: At fixed `(i, j, raw, c_ticket)`, `(e.2.2.1, s) ∈ Tables D × Fin N` factors `Fin N` into `(S, salt) ∈ (Loc → BitVec 256) × (Message → BitVec 256)` times uniform/conditional fibers of constant total count `N / (|Loc → BitVec 256| · |Message → BitVec 256|)` independent of `(S, salt)`. Swapping `(S c.1, salt m)` with `e.2.2.1` at the `Gen (key i j)` seed and salt queries in `D` (disjoint from `request (installationSeed (key i j))` by `SignLogInstalledGridGenuine2752.{request_low, salt_byte, deep_low}`) bijects `{e // (coinAt e, physical i j e) = (c, y)}` onto `{e // (coinAt e, original e i j) = (c, y)}`.
3. **`stable` (`liveCount` under `y ↦ overlay A y z`)**:
   Take `v = ⟨e, he⟩` with `coinAt e = c`, `Q_fresh.mask i j D v = A`, `physical i j e = y`, and `(S, salt, sk_dum, x_dum, some fib) := dec_K b_k h s` (`h := e.2.2.1`). Put `h' := overlay A h z` (`g' := extend D ∅ h'`). Because `A = {q : D | q.val ∈ freeP G.fams G.Δ (key i j)}`:
   - *(L1 — Genuine addresses)*: `freeP` excludes `Gen (key i j)`, so `A` contains no `request (installationSeed (key i j))`, `saltQuery (key i j) m`, or `y = 0` `Bottom` `(key i j)` query;
   - *(L2 — Deep chain & `Φ_S`)*: `freeP` excludes non-seed prescribed `Deep` packets `packet (U S g) l` (`¬ FreeDeep`), so `ReaderInstalledDeep2752.labels_eq` gives `U S g' = U S g`, hence `Z_p(S, h') = Z_p(S, h)`, and `Φ_S h'` agrees with `Φ_S h` outside `Φ_S(A)`;
   - *(L3 — Constant `DirectGate`)*: `pinnedRow` puts `DirectGate.Direct` in `recorded` and `fixed`, so `DirectGate.Direct` is disjoint from `A`;
   - *(L4 — Top scan & upper walk)*: `scanInput` puts `TopReplay.keptScan raw g` in `keep` and `fixed`, and `(upper g).cells` contains all `PlaceLayers.cls` upper-tree queries, so `N2` (`queryList_and_eval_eq`, `extra_scan_fixed`) gives `TopReplay.normalized raw g' = TopReplay.normalized raw g`, `keptScan raw g' = keptScan raw g`, and `UpperWalk.undo raw g' D = UpperWalk.undo raw g D` on `chainPacket`;
   - *(L5 — `rootCells` & `packetKey`)*: `compiled` puts `rootCells g pair` in `keep` and `fixed` (disjoint from `A`), preserving `rootCells`, `packetKey`, and `treeAt`;
   - *(L6 — Active & inactive owner cache + `focusedFoot`)*: At inactive `¬ active p`, `extraRecorded` + `quarterExam` / `Menu.Q` retains all low-degree ring queries and `20 · owners p` valid `Z_p`-quarter queries outside `A`, fixing `ordinaryVector` and keeping `¬ active' p`; at active `active p` (`clearAt`), every query in `focusedFoot` of `Φ_S h` (`endpoints`, `ht3`, `top`, `suffix`, `branch`, and `Z_p`-shifted `localNeed`) is prescribed in `U ∪ R ∪ Q ∪ M` (disjoint from `A`), so `N2` (`focused_replace` + `focusedFoot_same`) on `(Φ_S h, Φ_S h')` gives `decisions hb C (Φ_S h') = decisions hb C (Φ_S h)` (`fresh'` stays `true`!) and identical `d.cache`, `d.quarterExam`, and mask `Q_fresh.mask … = A`!
   - *(L7 — Frame & `decode_kernel` fiber bijection)*: By `ReaderInstalledMessage2752:51`, `F_msg ∩ A = ∅`, so `h'|_{F_msg} = h|_{F_msg}` and `dec` is unchanged; thus **`K b_k h' x = K b_k h x` for all `x : X_ker`**. By `decode_kernel`, `{s₀ : Fin N // dec_K b_k h s₀ = x} ≃ {s' : Fin N // dec_K b_k h' s' = x}` (`Fintype.equivOfCardEq`), sending `(h, s)` injectively to `(h', s')` with identical `(S, salt)` and `physical i j e' = overlay A y z`!
4. **`Room`, `count`, and `transfer`**:
   `N4` `columnOfCounts` yields `L_col : ColumnLaw Q_fresh coinAt original`. Lifting `π'` across `stripPrefix` (`matchedMemberTab2752` on `N5b`, where `transportedTuple_eq` identifies the member template `P := plan (compiled (directRows d hb) Q) sites` with `Q_fresh ∘ move`) and applying `N4` `room_of_transport` (`aux := fun _ _ _ => Equiv.refl _`) proves `SignedRow.Room (directRows d hb) Q sites`. Finally, `SignedRow.unusableMass` gives **`count`** (`1.1.1.13.1`), and `SignedRow.poolReadout` + `Draw.physical_transfer` gives **`transfer`** (`1.1.1.14`). $\square$

---

### 2. Falsification & Live Lean-Audit Results (`tools/falsify_reader_hyp2_kernel.py`)

All `4/4` checks in [`tools/falsify_reader_hyp2_kernel.py`](../../tools/falsify_reader_hyp2_kernel.py) PASS in `0.474 s` (zero Lean/Lake builds):

| Check | What Was Audited / Tested | Result & Counterexamples Caught |
|---|---|---|
| `H2.1` | Live git-tree audit of `9` modules on `e6fcacf71b` (`Uniform2752ReaderInputs2752`, `N1`, `N3`, `N4`, `N5b`, `N7`, `DecodedRows`, `InstalledDeep`, `PMQuarter`) + `2e6279743a` (`DirectCache`, `AtDraw`) | **PASS**: Verified all target headers; measured `DirectCache.lean = 7,222 B` (single `.val.2.2.1` at line `139`) and `AtDraw.lean = 7,132 B` (`0` `.val.2.2.1` hits; avoidable by trimming `directPopulation`). |
| `H2.2` | Deep-zero quarter-base shift involution `Φ_S` across `3 × 729 = 2,187` `(S, h)` pairs (including malformed quarter & `F_msg` cells) + `same` (Eqs. 1–2) | **PASS**: `Φ_S (Φ_S h) = h`, `Z_p` & `F_msg` fixed, common usability `u = 4/9` across every `S`; caught **`432` usability mismatches** when `Φ_S` is omitted. |
| `H2.3` | Exhaustive `69,120`-row end-to-end test of `N1` `Block.finish`, `sel = coinLaw × sfDraw` (unequal fiber sizes `2` & `1`), `K`, `decode_kernel` (`N = 96`), `stripPrefix`-lifted `π`, `Match.panel` digest agreement on `tab u`, `idle`, and `rowCount` | **PASS**: Exact rational equality on all **`768/768` `(b, r_starts, H_obs)` `rowCount` triples**; caught **`17,280` `idle` violations** if `tagRow` omits `∘ π'`, and falsified prefix-scrambling `match_rows` on `Tp 2 × Fin 96`. |
| `H2.4` | `2,048`-row `7`-layer `directRows` model (`request`, `(S, salt)` `physical` overwrite, `Ndeep` `Z_p`, `DirectGate`/`keptScan`, inactive `extraRecorded + quarterExam`, active `Z_p`-focused `localNeed`, plus adversarial per-table `dec_K` slot reversal) | **PASS**: `allRows`, `liveCount` stability (even under reversed `dec_K` slot numbering!), `ColumnLaw.law`, and `Room` hold identically; falsified both `drop_Ndeep` and `drop_inactive_extraRecorded` (`2/2` ablations broken). |
