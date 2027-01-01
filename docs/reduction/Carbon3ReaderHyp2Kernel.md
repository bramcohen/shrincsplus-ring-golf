# Concrete Posterior-Kernel & `MenuSource` Row Instantiation (`RemainingReaderHypotheses` (2), Census `1.1.1.13.1–2`)

Target baselines:
- `origin/bramcohen/neon-2-reader-456` @ `e6fcacf71b` (`Uniform2752ReaderInputs2752`, `N1–N7`, `Bridges 1–6`, `M1–M5`)
- `origin/bramcohen/astra-w22-nonce` @ `90e738c019` (`Uniform2752NoncePoolFields.poolInput`, `PoolReadout.poolReadout`, `PoolComplete.{completePopulation, roomOfColumn}`, `TopPopulation.scannedPopulation`)
- `origin/bramcohen/astra-w23-physical-uniform` @ `2e6279743a` (`Uniform2752NonceDirectCache.{DirectData, pinnedRow, directSource, directRows}`)

---

## Stage 1 — Approach, Traps Caught, Exact Lean Interfaces, and Cost Estimates

### 1. Exact Scope Discharged in `Uniform2752ReaderInputs2752.RemainingReaderHypotheses`

On `e6fcacf71b:src/Uniform2752ReaderInputs2752.lean`, `RemainingReaderHypotheses a Q D hb sel leaf K V R'` (`D := PopulationScope.domain a Q`, `hb := PopulationScope.bank a Q`) requires instantiating the abstract `N3` (`ReaderKernelMatch2752`), `N4` (`SignLogInstalledGridTransport2752`), `N5b` (`ReaderInstalledTransport2752`), and `N7` (`ReaderSourceObservation2752`) machinery on concrete 2,752-byte `MenuSource` / `directSource` rows to close:
1. Concrete selector `sel`, panel builder `leaf : tg.T.B → ReaderLeaf`, and decoder index `R' := Fin N` (`hRows`, `neSpace`);
2. Concrete posterior rational kernel `K` on `(rowBase = (raw_ticket, coin_ticket), h_phys : Tables D)` decoding `(S, salt, z_leaf, ic, fib_or_none)` with **Eqs. (1)–(2)** (`same` for `matchedPerm2752` on `Rows tg.T a D R'`) and **`rowCount`** (exact joint `(tagRow, obsHead)` empirical count on `Rows tg.T a D R'`);
3. Concrete `MenuSource` / `DirectCache.directSource` template `P`, `Usable := (installedDraw …).usable`, **`count`** (`SignedRow.unusableMass`, Census `1.1.1.13.1`), **`liveCount` stability** from `N2` (`ReaderFocusedFoot2752`) feeding `columnOfCounts` + `matchedRoom2752` (`SignedRow.Room` → `poolReadout` + **`transfer`**, Census `1.1.1.13.2`, `1.1.1.14`).

---

### 2. Four Concrete Coupling Traps Caught Before Coding (and How the Approach Solves Each)

1. **Trap A — Lifting `π` Across `stripPrefix` Without Scrambling `gridPrefix` (`Tp (min 4 (Q - 2))`) or Breaking `idle`**:
   - In `N7` (`ReaderSourceObservation2752.lean:51–98`), `P` lives on `E := Rows tg.T a D (Tp (min 4 (Q - 2)) × R')`, while `gridRow ω : Rows tg.T a D R'` and `gridPrefix ω : Tp (min 4 (Q - 2))` split `R` via `stripPrefix`, and `rowCount` counts `Rows tg.T a D R'`.
   - If `matchedPerm2752` were called directly on `E = Rows tg.T a D (Tp 4 × R')`, `Fintype.equivOfCardEq` inside `match_rows` could mix `Tp 4` across `(h, s)` fibers, breaking independence of `gridPrefix ω` from `(tagRow, obsHead)`!
   - **Fix**: Construct `π' := matchedPerm2752 tg.T a D R' fresh' same'` on **`E' := Rows tg.T a D R'`** first, and lift to `E` by identity on the prefix:
     $$\pi := \text{stripPrefix}^{-1} \circ (\pi' \times \text{Equiv.refl }(\text{Tp }(\min 4 (Q - 2)))) \circ \text{stripPrefix}.$$
     Define **`tagRow := tagRow_fresh ∘ π'`** and **`obsHead := obsHead_fresh ∘ π'`**. Then:
     - `gridPrefix` is untouched;
     - Reindexing `Rows tg.T a D R'` by the bijection `π'` preserves `rowCount` identically;
     - Whenever `¬ Usable ω` (`oldEligible u₀ = false`), `fresh' (π' u₀) = false`, so `tagRow (gridRow ω) = none` (**discharging `idle` automatically**), while on `Usable ω`, `(tagRow, obsHead)` reads the exact transported row `π' u₀` executed by `SignedRow`!

2. **Trap B — Keeping `N1` (`ReaderForwardLeaves2752`) & `Uniform2752ReaderInputs2752` Signatures `0`-Edit While Varying `(r, H)` at Fixed Active Tag `b : tg.T.B`**:
   - On `e6fcacf71b`, `N1` defines `forwardLeaves D hb C := forwardLeavesOf D unitDraw (fun _ _ => Block.finish (D → Ans))`, so a leaf `z : Z` is `(raw_idx, sk_dummy, (), x₀ : D → Ans)` (`L.p z = rawMass r · 2⁻²⁵⁶ · (2⁻²⁵⁶)^{|D|}`). Meanwhile `ReaderLeaf` needs `coins : Coins` and `desk.selector : FibTab`, AND `rowCount` requires `obsHead e = (r_starts, H_obs)` to vary over `tab r0Dist × ST dec_l` at a **single fixed** `b : tg.T.B`, while `Match.panel` (`ReaderInstalledPanel2752:102`) reads `H_obs` from the actual physical table `h_phys|_{F_msg}` (`F_msg := univ.image msg ⊆ D`, low byte `3`)!
   - **Fix (zero edits to `N1` or `Uniform2752ReaderInputs2752`)**:
     - Notice `F(raw, sk, x₀) = decisions hb paidFocusedCalls x₀` (`ReaderMeasureMask2752.at_key`) reads only `Bank.book` (low bytes `{0, 1, 2, 4}`), **completely independent** of `sk_dummy` and of `x₀|_{F_msg}` (low byte `3`, `ReaderInstalledMessage2752.msg_low`).
     - Set `sel l := posProdDraw (coinSample a).law (sfDraw dec_l)`, sampling `(ic, fib)` (`coins = (coinSample a).out ic`, `fib ∈ support(SF dec_l)`), where `dec_l := decoderP point2752 (inputOf raw (x₀|_{D \setminus F_msg})) (decisions hb C x₀)` depends only on `(raw, x₀|_{D \setminus F_msg})`.
     - In the posterior kernel `K` at `(b_base = (raw_ticket, coin_ticket), h_phys)`: sample `sk_dummy` (`2⁻²⁵⁶`) and dummy frame words `x_msg_dum : F_msg → Ans` (`(2⁻²⁵⁶)^{|F_msg|}`) uniformly and splice `x₀ := patch(Φ_S(h_phys)|_{D \setminus F_msg}, x_msg_dum)`; read **`H_obs := rawH dec_l (h_phys|_{F_msg})`** directly from `h_phys|_{F_msg}`; sample `fib` from the conditional fiber posterior (`fib((r', m), H_obs(r', m)) = h_phys(msg r' m)`, and `unifFiber dec_l opt'` for `opt' ≠ H_obs(r', m)`); and sample `(S, salt)` uniformly (`2⁻²⁵⁶(|Loc| + |Message|)`), setting `r_starts := starts salt`.
     - By `Uniform2752ReaderDecodedRows.decoded_rows` (`Fresh.joined` Bayes identity `(c(opt)/2²⁵⁶) · (1/c(opt)) = 2⁻²⁵⁶`), summing `h_phys|_{F_msg}` against the conditional `fib` kernel yields **`Pr_{SF}[fib] · Pr_{ST}[H_obs]`**, while `(rawMass r · 2⁻²⁵⁶ · (2⁻²⁵⁶)^{|D|}) · (wt_coin ic · Pr_{SF}[fib]) = L.p z · (sel l).wt (ic, fib) = tg.T.w b`, giving **`rowCount` with exact rational equality**!

3. **Trap C — Quarter-Base Zero Shift Between `paidFocusedCalls` (`zeroMenu = (0, 0)`) and Physical `Menu.Q` (`Z_p = ordinaryZeros S h p`)**:
   - `paidFocusedCalls` (`ReaderFocusedPrepared2752:62`) tests `ownerExitOne` at zero-base quarter addresses `packets p (0, 0) j`, whereas physical `Menu.ordinary S h` (`ReaderInstalledOrdinary2752:62`, `ReaderInstalledDeep2752`) hashes deep seed `S : Loc → BitVec 256` down to `Z_p(S, h) := ordinaryZeros S h p` and reads `packets p Z_p j`.
   - **Fix**: Because `Z_p(S, h)` depends only on `S` and non-quarter queries `ReaderPMQuarter2752.mask h` (`deepQuery` has low byte `0` with `¬ isQuarter`), for every `S : Loc → BitVec 256` the map `Φ_S : Equiv.Perm (Tables D)` swapping `tupleCells p (0, 0) j ↔ tupleCells p (Z_p(S, h)) j` at each `(p, j : Nonces p)` is an **exact involution** (`Φ_S (Φ_S h) = h`) fixing `mask h` (and hence `Z_p`), upper trees, `request`, `Salt`, and `F_msg`.
   - Defining fresh usability on `(h_phys, S)` via `h₀ := Φ_S h_phys` (`usable (decisions hb paidFocusedCalls (Φ_S h_phys))`) makes physical `Z_p`-base replay agree bit-for-bit with zero-base `paidFocusedCalls`, while `Φ_S`'s bijectivity preserves the uniform marginal of `h₀` at every `(raw, coin, S)` — making **`same` (Eqs. 1–2)** a 5-line cardinality identity!

4. **Trap D — Genuine `(S, salt)` Overwrites in `N4` `columnOfCounts` (`physical` vs `original`) + `DirectCache.directSource` (`2e6279743a`)**:
   - `Q_fresh.fixedTable i j D u` (`Ordinary.installedGate` via `placeT`) overwrites `request (installationSeed sk)` with `raw`, `saltQuery sk m` with `salt m`, and `y = 0` `Bottom` packets at `sk = key i j` with `S c.1`.
   - Setting `physical i j e := placeGenuine (key i j) raw (S_of s) (salt_of s) e.2.2.1` (using the independent uniform `(S, salt)` coordinates of `s : Fin N`) satisfies:
     1. **`fixed`**: `physical i j u.val q = Q_fresh.fixedTable i j D u q` outside `Q_fresh.mask i j D u`;
     2. **`allRows`**: because `(S_of s, salt_of s)` is uniform and independent of `(raw, coin, e.2.2.1)`, replacing the `Gen (key i j)` salt and `y = 0` seed coordinates of `original e i j` preserves `(coins e, physical i j e) ~ (coins e, original e i j)` (`NonceColumnAudit2752` §2);
     3. **`stable` (`liveCount` stability)**: `A = Q_fresh.mask i j D u` excludes all `Gen (key i j)` queries (`request`, `saltQuery`, `y = 0` `Bottom`), all non-seed deep chain packets (`ReaderInstalledDeep2752.labels_eq` ⇒ `U S h' = U S h` and `Φ_S` unchanged!), `DirectGate.Direct` (constant address set in `DirectCache.pinnedRow`), `TopReplay.keptScan` + upper walk + `rootCells` (`N2`: `queryList_and_eval_eq`, `extra_scan_fixed`), inactive `extraRecorded` + `quarterExam`, and active focused owner reads (`N2`: `focused_replace` + `focusedFoot_same` via `Φ_S`). Thus `(h', s)` stays live with identical mask `A` and `physical i j e' = overlay A (physical i j e) z`!
   - Also note: `2e6279743a:src/Uniform2752NonceDirectCache.lean:112` has one pre-`MemberTab` literal `t.val.2.2.1` (`(directSource d t).supplied hb t.val.2.2.1`), which becomes `MemberTab.tab t` when ported onto `e6fcacf71b`.

---

### 3. Minimal Lean Module Plan & Cost Estimates for `neon-2`

Zero edits to `N1–N7` (`ReaderForwardLeaves2752`, `ReaderFocusedFoot2752`, `ReaderKernelMatch2752`, `SignLogInstalledGridTransport2752`, `ReaderInstalledTransport2752`, `SignLogInstalledGridUsableRecord2752`, `ReaderSourceObservation2752`). Port `Uniform2752NonceDirectCache` (`1` line `MemberTab.tab t` update) plus **4 small additive modules (`K1–K4`)**:

| Module | Role / Discharged `RemainingReaderHypotheses` Fields | Source Bytes | Linux VM Check Time |
|---|---|---|---|
| `K0`: `src/Uniform2752NonceDirectCache.lean` *(port from `2e6279743a` + `[MemberTab]` at line `112`)* | `DirectData`, `pinnedRow`, `directSource`, `directRows`, `directScan`, `directCache`, `directPopulation` | `4,938 B` (`measured` at `2e6279743a`) + `80–160 B` (`estimated` `[MemberTab]` binder) | `8–15 s` (`estimated`) |
| `K1`: `src/ReaderQuarterShift2752.lean` *(new)* | `Φ_S : Equiv.Perm (Tables D)` swapping `(0, 0) ↔ ordinaryZeros S (mask h) p` (`Φ_S_involutive`, `Φ_S_mask`, `Φ_S_msg`, `fresh_card_eq` proving Eqs. (1)–(2) `same`) | `4,600–6,400 B` (`estimated`) | `8–16 s` (`estimated`) |
| `K2`: `src/ReaderConcreteKernel2752.lean` *(new)* | Concrete `sel` (`(coinSample a).law × sfDraw`), `K` (`(S, salt, sk_dummy, x_msg_dum, fib)`), `decode_kernel` instantiation `R' := Fin N`, `stripPrefix`-lifted `π`, `tagRow`, `obsHead`, and **`rowCount`** + **`idle`** (`1.1.1.13.2`) | `6,200–8,600 B` (`estimated`) | `12–24 s` (`estimated`) |
| `K3`: `src/ReaderMenuMaskStable2752.lean` *(new)* | 7-layer `liveCount` stability on `directRows` / `MenuSource.build` + `compiled` (`labels_eq` + `N2` `focused_replace`/`focusedFoot_same`/`extra_scan_fixed` + `Φ_S`), `physical` `(S, salt)` `allRows`, `columnOfCounts`, and `matchedRoom2752` → `SignedRow.Room` | `6,400–8,800 B` (`estimated`) | `12–25 s` (`estimated`) |
| `K4`: `src/ReaderConcretePopulation2752.lean` *(new)* | Instantiates `matchedMemberTab2752` (`N5b`), `SignedRow.unusableMass` (**`count`**, `1.1.1.13.1`), `poolReadout` + `Draw.physical_transfer` (**`transfer`**, `1.1.1.14`), and packages `P, Usable, count, transfer, tagRow, obsHead, rowCount, idle` into `Uniform2752ReaderInputs2752` | `4,800–6,800 B` (`estimated`) | `10–20 s` (`estimated`) |

- **Total module delta**: `+5` `.lean` files (`1` ported from `2e6279743a` + `4` new `K1–K4`, `estimated`; `0` edits to `N1–N7`).
- **Total source-byte cost**: `27,000–35,700 B` (`estimated`, including `4,938 B` `measured` `DirectCache` port; `22,000–30,600 B` `estimated` net new `K1–K4` code).
- **Avoided churn / saving**: Saves `8,000–14,000 B` (`estimated`) and avoids re-checking `N1`/`N7`/`Uniform2752ReaderInputs2752` (`~40–75 s` `estimated` VM time saved) by placing `(coinSample a).law × sfDraw` in `sel` and lifting `π'` across `stripPrefix` instead of refactoring `forwardLeaves` or `RemainingReaderHypotheses`.
- **Total incremental Linux VM check time**: `50–100 s` (`estimated` across `K0–K4`; `K0`, `K1`, and `K2` build in parallel in Wave 1, `K3` in Wave 2, `K4` in Wave 3).
