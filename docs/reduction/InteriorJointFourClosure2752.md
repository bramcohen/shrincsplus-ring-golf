# Premise Decomposition, Margin Audit, and Closing Proofs for Census `6.2.2.10–13` (`Low.joint`, 2752)

## 1. Top-Level Premise Chain and Existing Branch Reconciliation

At `Uniform2752FinalAssembly2752.lean:69–71` on `bramcohen/int3-final-assembly` (`8b0dacbaa7`), the top-ranked open low-bill input is `LowInputs.joint`:

```lean
joint : 2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
  Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

On `bramcohen/astra-w22-interior` (`79dac89eb9:src/Uniform2752InteriorBandAssembly.lean:51–60`), its producer is `InteriorFold.Bands.joint_of_kernel`:

```lean
theorem joint_of_kernel {f : Kernel} {sched : Schedule}
    (pos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases selected k (i.val+1), sched k (i.val+1) c a r)
    (hf : Sound f sched) (cert : Certified f) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

### Reconciliation with `bramcohen/astra-w23-m1-joint` (`40a0e93077`)

While `StepCensus2752.md:3627–3630` on `8b0dacbaa7` still listed `6.2.2.10–13` as four Stage-2 unwritten paper estimates (`JointFourCosts2752` at `0f442c563`, `JointDomination2752` at `c1570099c`, `JointExactFour2752` at `5ec9382e2e`), **`origin/bramcohen/astra-w23-m1-joint` at `40a0e930774ef0b0c2e410d781ad5c66fb813493` already adds `161` `sorry`-free Lean modules (`687,920` B measured) beyond `79dac89eb9`**.

Specifically, `Uniform2752InteriorJointFixed.jointOfFixed` (`40a0e93077:src/Uniform2752InteriorJointFixed.lean:90–94`) and `Uniform2752InteriorJointLedger.jointOfLedgers` (`40a0e93077:src/Uniform2752InteriorJointLedger.lean:82–86`) **already instantiate `joint_of_kernel`** with `f := bookKernel`, `sched := pooled`, `pos := pooledPos`, `dom := pooledDom`, and `cert := bookCertified`, reducing `LowInputs.joint` to three concrete inputs:

```lean
theorem jointOfLedgers (L : Ledgers) (tests : LedgerTests L)
    (books : BookTests (Dated.kernel (supplyOf L))) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

where, for each `k : Fin 3`, `4 ≤ q ≤ 28`, and live `c ∈ cases selected k q` (`9,704` total selected cases across `75` `(k, q)` pairs), `LedgerProof (L k q c (previous k q c)) k q lo hi c hc` requires:
1. **`paid : Dated.RawPaid c (l.data q c) needs`** and **`live : Dated.Populated needs`** (local matrix envelope domination, `6.2.2.13`);
2. **`dark : DarkOK (ledgerSource k q lo hi pick t) c t l.rate`** (discharged for positive guard rates `∀ f, 0 < l.rate f` by `Uniform2752InteriorJointDark.noDark`);
3. **`product : floorPrice (ledgerSource k q lo hi pick t) c t l.rate ≤ ∏ i, rowPrice k q t l.rate w i`** (equivalent via `quoteFloor` + `pinnedTests_iff` to `PinnedTests` on `pinnedTotal`, closed jointly by **`6.2.2.10` + `6.2.2.11` + `6.2.2.12`**);
4. **`rows : Dispatch (varyingSource k q lo hi (traceMenu k q lo hi c pick)) ... i.val (enter t i)`** (reduced via `Uniform2752InteriorJointLiveRows.liveRows` to `ForcedOps k l` + `PhysicalTests`, closed by **`6.2.2.12` + `6.2.2.13`**);
5. **`books : BookTests (Dated.kernel (supplyOf L))`**: the `75` integer pair inequalities `257 * pairY f k q ≤ 256 * pairY bookKernel k q` (`6.2.2.13`).

---

## 2. Cheapest Falsifying Check First: Truth & Margin Summary

Reproducible check: `python3 -I -B docs/reduction/scripts/InteriorJointFourClosure2752.py` (registered in `docs/reduction/replay.toml`).

| Obligation | Falsifying check & scope | Verdict | Measured margin / tightness |
|---|---|---|---|
| **`BookTests`** (`75` pairs, `9,704` cases) | All `9` zero-book cases (`x.x = 0`) + all `616` cases in the `12` smallest-tick `(u, q)` pairs (`u ∈ {16,32,64}`, `q ∈ 4..9`, incl. sub-tick `u=64, q=4`) | **TRUE** | `9/9` zero-book cases give exact `y = 0`; `607/607` nonzero bands satisfy per-band `257y ≤ 256x` (worst band `u=64, q=4, j=27, triple=true, e=4`: `257y / 256x = 0.945357`, **`+5.464%` margin**); tightest pair `(u=64, q=4)` has `256X - 257Y = +3,912,409,334,787,857,452,505,998,411` (**`+0.075474` net ticks = `+6.144%`**); aggregate 75-pair room **`~11.8%`** (`2,220,768,243` vs `2,526,823,402` old non-spill ticks, measured) |
| **`6.2.2.10` Extraction** | Record fiber multiplicity, owner cancellation, late-tree occurrence cap (`JointTermSize2752.py`) | **TRUE** | **Exact identity + multiplicity `≤ 1` injection** (`0` algebraic loss; late-tree active support `≤ min(q, 192)`, measured) |
| **`6.2.2.11` Prefix geometry** | All `11,273` `ExitFrame` intervals & `8,073` site timings / `214,016` extra-arrival pairs (`JointPrefix2752.py`) | **TRUE** | **Exact integer exclusion `|E| ≥ d`** (`0/11,273` and `0/214,016` failures; `3,815` pairs strictly require `BandOrder.moved`, measured) |
| **`6.2.2.12` Staged prices** | All `19,425` first-rate coordinates across `925` rates (`JointRateAudit2752.py`), `86,826 + 87,834` donor rows (`JointDonorAudit2752.py`), `200` `128`-word blends (`JointMixAudit2752.py`) | **TRUE** | `19,425/19,425` pass (`3,094` zero ties, `3,577` positive ties, `12,754` strict room; diagonal `R = Front.rate n cap` mandatory as endpoint-only misses `19` coords); `174,660/174,660` donor rows pass (measured) |
| **`6.2.2.13` Exact local rows** | `38,406` (`JointHistoryPilot`) + `61,440` (`JointWideRows`) + `45,150` (`InteriorJointFourClosure2752.py` across `5` adversarial bands incl. zero-book, false-converse `blend`, `u=16` `extra=2` triple, and 2-block carried forced code) | **TRUE, EXACT-ZERO TIGHT** | **`0` violations across `45,150` replay tests (`140,000+` combined)**, **but core cells hit exact `0.0` slack (`lhs == rhs`)** both on unchanged empty cells (`160` ties across the `5` replay bands, `92`/band at `u=16, j=1`) **and on forced-day cells** (`32` ties across the `5` replay bands, incl. `8` at `u=32, q=28, j=7, b=2, force=2, c=h=0`), `4.07e-99` on positive-token core (`u=16, q=28, b=0, c=21, h=2`), `8.07e-14..9.37e-12` on mixed cells, `0.141..0.592` on folded tails (measured) |

**Immediate design constraint from the falsifying check**: Because `6.2.2.13` has **zero local reserve (`lhs == rhs`)** on both plain and forced core cells, no upward rational rounding prior to `Core.masks`'s single integer `cdiv` is valid, `Cross` (`max L + max R ≤ A + B + T`) must be discharged via summed `c`-demands (`crossOccurrences`), and the `257/256` `handoff` factor may be applied **only once** (at the first block `b = c.2.2 / 4`).

---

## 3. Stage-by-Stage Premise Statement and Closing Paper Proof (`6.2.2.10–13`)

### 3.1 Census `6.2.2.10` — Extraction for the Joint `SourceCheck`

1. **Exact Lean obligation (from `LedgerProof.product` via `quoteFloor` and `pinnedTests_iff`, `Uniform2752InteriorJointPinned.lean:119–134`)**:
   For fixed `(k, q, lo, hi, c, u : Trace11)`, menu selector `pick : Trace11 → ℕ` (`menu := menuAt q (pick u)`, `S := fromTickets k q lo hi menu`), initial center set `I ∈ powersetCard u.1.2.2.1.val univ`, and `Viable` offset pattern representative `o := repAt (finalState u).2.2.1.val d`, prove:
   ```lean
   pinnedTotal S c u I o ≤
     (orderedCount (finalState u).2.2.1.val o.2 : ℚ) *
       (l.rate (finalState u).2.1.val / 2048)^o.1.val * ∏ i : Fin 11, rowPrice k q u l.rate w i
   ```
   where `pinnedTotal S c u I o = ∑ t with accepts o t = 1, ∑ f : RosterFor q u o, startMean k I (forcedDraw S c u (I, o) t f)`.

2. **What is already proved on `40a0e93077` (`0` `sorry`s)**:
   - `pinnedExact` & `pinnedTests_iff` (`Uniform2752InteriorJointPinned`);
   - `sliceImage`, `meanPaid` (`Uniform2752InteriorJointSliceImage`), and `recordImage` / `recordSupport` (`Uniform2752InteriorJointRecordImage`);
   - `compulsorySplit` (`Uniform2752InteriorJointCompulsorySplit`) and `orderAverage` (`Uniform2752InteriorJointOrderAverage`, converting `(∏_{i : Fin 4} 1 / |E_i|!)` dated extra-arrival permutations into a single uniform `1 / m!` block order);
   - `ownerCancel` (`Uniform2752InteriorJointIntervalMean`, canceling `(16 * 2^k - 1)^{q - |I|} * 2^{200}` against `pinScale`) and `rankProduct` (`Uniform2752InteriorJointRankProduct`, factoring the 11-block shared-target rank expectation into `∏_{b : Fin 11} avg_{y, t} vectorTest`).

3. **Closing paper proof for the remaining `~3–6` glue modules**:
   - **Step 10.A (Outer parameter fiber & record encoder `enc`)**: Fix an accepted column tuple `t` (`accepts o t = 1`, of cardinality bounded by `orderedCount n o.2` once `actualColumn` is summed at the end). Define the outer fiber key `v : OuterKey k q u o` recording `(targetCore R, nearAgeAndOutcome, unlabelledTokenLifetimes, orderedExtraDates E, actualMasks)`. Define the dependent occurrence record `Ω v` storing `(terms : ∀ s : Slot, OrdTermAt s, label : Present v terms → Fin q)` normalized to `fallback : Fin q` (`⟨0, by omega⟩` since `4 ≤ q`) outside `present`.
   - **Step 10.B (First injection — per-draw multiplicity `≤ 1`)**: On a fixed original draw `(a, r)` and fixed `t`, suppose `(f₁, idx₁)` and `(f₂, idx₂)` have nonzero `termPiece` and `enc a r (f₁, idx₁) = enc a r (f₂, idx₂)`. Equal `terms` give `idx₁ = idx₂` (each `OrdTerm` branch `.unit`, `.direct`, `.outer`, `.earlyPoly`, `.lateTree` and `FirstIndex = ↥largeArcs ⊕ Fin smallSeq.1` projects injectively). Surviving token end-dates determine `(centersAt k a r 44).toList`, and recorded guard labels determine `f_r (.inr ·)`, so `recordsUnique` forces `f₁ = f₂`. Applying `recordSupport` + `sliceImage` rewrites `∑ f, startMean k I (forcedDraw ...)` as `∑ v, ∑ x : Ω v, startMean k I (groupDraw enc termPiece ⟨v, x⟩)` where each `(v, x)` has indicator `≤ 1` per `(a, r)`.
   - **Step 10.C (Interval factorization & second injection)**: Only *after* grouping by `(v, x)` drop the negative least-witness, menu-selection, and unselected-column predicates. On each label `l : Fin q`, chronological prescriptions partition `[0, 45)` into pairwise-disjoint bit intervals (`wordCover` / `Intervals.sep`): endpoint congruences `2^{s-v} X + r ≡ Z (mod 2049)` (`T_y`) on `[v, s)`, arrival/separate-exit single turn bits `[s, s+1)`, and run agreement/divergence intervals `[r, d+1)` or `[r, 44)`. At fixed owners and target core `R`, `ownerCancel` cancels `(u - 1)^{q - |I|}` and `(u · 2^{44})^{-1}`, while `rankProduct` factors the rank-vector expectation across the `11` disjoint block coordinates into `∏_{b : Fin 11} p_b(v)`. Finally, `Ω v` embeds injectively into `M.Histories (A ∪ insert L.first R) (Ω v) (Fin q)` via fallback extensionality outside `present`, handing the inner sum `∑_{x : Ω v}` directly to `meanPaid` + `discountedMass`.

---

### 3.2 Census `6.2.2.11` — Prefix Geometry for the Joint `SourceCheck`

1. **Exact Lean obligation (`D.Prefix b` in `Uniform2752InteriorHistoryMatch.lean` / `Uniform2752InteriorJointDiscountedMass.discountedMass`)**:
   For the pruned physical history model `D : (L.model.prune live).Histories (A ∪ insert L.first R) (Ω v) (Fin q)` at each outer fiber `v`, supply `prefixes : D.Prefix b` consisting of:
   - `rank : (ρ → Conf ι) → ι → ℕ` injective on `M.U I_roots c`, defined by the ordinal `BandOrder.ordinal j N (a y) (tie y)` of lexicographic key `(s / 4, BandOrder.moved j (4 * (s / 4)), s, tie)`;
   - `last` (`D.Linked c (rank c)` via `linked_of_last`): every matched head `y ∈ (D.src x).heads` has `rank ((D.src x).tail y) < rank y` and identical label on tail and head;
   - `nonhead` (via `Histories.nonhead_at`): at every unmatched live site `y` (`∀ t, (c t).2 y = none`), construct a prefix-determined excluded set `E : Finset (Fin q)` of cardinality `|E| ≥ d y` such that `D.labs c z y ∉ E` for **every** extension `z : D.Ext c` satisfying `Replay.agrees (M.U I_roots c) (rank c) y f (D.labs c z)`, and bound the sum of reachable short-edge exit excesses by `∑ l, exits l ≤ A`.

2. **What is already proved on `40a0e93077` (`0` `sorry`s)**:
   - `Histories.forced_at`, `Histories.nonhead_at`, `Histories.linked_of_last`, `Histories.compare` (`Uniform2752InteriorHistoryMatch`);
   - `phaseOrder`, `latestFibre`, `movedLatest` (`Uniform2752InteriorJointLatestRank`);
   - `firstPairInj`, `firstNames` (`Uniform2752InteriorJointFirstIndices`) and `firstAway` (`Uniform2752InteriorJointFirstAway`);
   - `requestAway`, `orderedAway` (`Uniform2752InteriorJointRequestAway`), `markerAway`, `markerFrame`, `markerGap`, `crossingSlot`, `arrivalFrame`, and `extraExclude`.

3. **Closing paper proof for the remaining `~2–4` glue modules**:
   - **Step 11.A (Prefix-computable active center sets `C_f(r)`)**: Because token birth contacts and fixed token end-dates belong to the outer fiber `v`, for any date `r` whose contributing birth contacts all have ordinal strictly below `rank y`, define `C_f(r) : Finset (Fin q)` by reading initial labels from `I` and arrival labels from `f` at their earlier birth contacts. By `Replay.agrees`, `C_f(r) = centersAt k a r r` on **every** live extension `z : D.Ext c` (`|C_f(r)|` equals the fixed active token count at `r`).
   - **Step 11.B (Five-role exclusion sets `E(y)`)**: Let `a = 4 * (t / 4)` be the root slot's block start:
     1. *Extra arrival in block `a` (tie position `l`)*: `E := C_f(a) ∪ {earlier extras in block a}`; disjoint and avoided by `extraExclude` + same-day tie separation, giving `|E| = c_a + l = d y`.
     2. *Pre-first request (`t < j`, date `s ∈ [a, a+4]`)*: `E := C_f(a)` (`|E| = c_a = d y`), avoided by `requestAway` / `markerAway`.
     3. *First-slot marker (`t = j`, chronological marker rank `l`)*: `E := (C_f(a) if s ≤ a+10 else survivors_f(a → a+4)) ∪ {earlier first markers in tie order}`; avoided by `firstAway` + `firstNames` injectivity, giving `|E| ≥ (c_a if s ≤ a+10 else c_a - e_a) + l = d y`.
     4. *Post-first request (`t > j`)*: `E := C_f(a + 4)` (`|E| = c_{a+4} = d y`). Every birth through `a + 3` has `s_birth / 4 ≤ a / 4` with `moved = false`, whereas `y` either has `s ≥ a + 4` (`s / 4 ≥ a / 4 + 1`) or lies in `[a, a+3]` with `BandOrder.moved j (4 * (s / 4)) = true`, so all births in `C_f(a + 4)` strictly precede `y` in `ordinal`, and `requestAway` + `crossingSlot` exclude `C_f(a + 4)` (even on boundary ties).
     5. *Guard request (`s = 44, z = true`)*: `E := ∅` (`d y = 0`).
   - **Step 11.C (Chronological last-record identity)**: For any unmoved site crossed inside a block (`s_1 < s_2`, `s_1 / 4 = s_2 / 4`, `moved(s_1) = true`, `moved(s_2) = false`), `arrivalFrame` + `markerFrame` supply `Framed tape (a x) (a z)`, so `movedLatest` equates the prefix-order `latest` record with the chronological `latest` record, establishing `last` (`linked_of_last`) and preventing duplicate exit-excess attribution (`∑ l, exits l ≤ A`).

---

### 3.3 Census `6.2.2.12` — Staged Prices for the Joint `SourceCheck`

1. **Exact Lean obligation (premises of `Uniform2752InteriorJointDiscountedMass.discountedMass`)**:
   Given `h : Cert K P I v` on a live selected case `c = (triple, cap_e, j)` and block-flag assignments `flags : Slot → Fin 8`, supply:
   - `sel` (subset-selection tariff inequality for `t ∈ A ∪ R`), `empty` (`κ t ∅ = 0`), `cost` (site rate cap), and `cut` (`n t ≤ d y`);
   - `pay : f.Payment L R triple fee (firstPrice early late c_j e_j)` with `fee = (upperRef q R_actual first triple K)[z] / 2^{224}` where `R_actual = (readFront K P I (flags L.first)).rate c_j e_j`;
   - `budget`: `b y + ∑_{t ∈ A} Δ t y + cutQuote + ∑_{t ∈ R} Δ t y ≤ p y - d y` on all `live y`;
   - `number` and `markers`: chronological rank bijection on `Mon L.first` with `p y ≤ (if date ≤ a+10 then early else late)` and `(if date ≤ a+10 then c_j else c_j - e_j) + rank y ≤ d y`.

2. **What is already proved on `40a0e93077` (`0` `sorry`s)**:
   - `discountedMass` (`Uniform2752InteriorJointDiscountedMass`);
   - `directionalBudget` (`Uniform2752InteriorJointLiveTransport`, proving the exact `budget` inequality from `Cert K P I v` + `Represent` ports!);
   - `middleSlot` (`Uniform2752InteriorJointMiddleSlot`), `outerWindows` (`Uniform2752InteriorJointOuterWindows`), and `discountSlot` (`Uniform2752InteriorJointSlotDiscount`);
   - `Cert.firstAge` & `firstRate` (`Uniform2752InteriorJointFrontRead`, aligning `s ≤ 4*(j/4)+10` and `firstPrice F.early F.late c e = (F.rate c e : ℚ)`);
   - `Cert.arrivalRead` & `Cert.guardRead` (`Uniform2752InteriorJointFlagProjection`);
   - `tripleRow` (`Uniform2752InteriorJointTripleRow`, discharging the entire `triple = true` `upperRef` comparison!).

3. **Closing paper proof for the remaining `~6–10` modules**:
   - **Step 12.A (Early polynomial unique-key domination — `earlyCoeff ≤ Sieve.Later.coeff`)**: In `polynomial K q c`, `split` produces `≤ 5 × 5 × 1,554 = 38,850 < 2^{20}` entries; induction on fuel `f = 20` shows `msort` outputs nondecreasing keys and `resolve`'s right fold merges equal keys into strictly increasing keys (`(keys T).Nodup`). By `Words.represents`, any two weight lists representing the same marker multiset `m` (`m.card ≤ 4`, `antichain id m`) are permutations and share the identical base-5 key `∑ 5^{\log_2 w}`, so `earlyCoeff`'s filter has `≤ 1` entry, bounded by `Sieve.Later.coeff`. Combined with `middleSlot` (early slots `j < t ≤ 35`), `outerWindows` (late slots `36 ≤ t ≤ 43` and pre-first direct/outer singletons), and `PricedSel.priced_sel`, this discharges `sel` and `empty`.
   - **Step 12.B (Nontriple first-sieve payment `pay` via `Catalog.grid_bill`, and triple payment via `tripleRow`)**:
     - When `triple = true`, `smallSeq` is empty (`m.card = 3`), and `tripleRow` (`Uniform2752InteriorJointTripleRow.lean:51–65`) bounds `∑_{m ∈ M} Model.falling R_actual 2048 3 ≤ (upperRef q R_actual first true K)[z+1] / 2^{224}` directly.
     - When `triple = false`, choose the **diagonal menu** `menu := menuAt q R_actual` at the trace's actual first-block entering count `c_j` and band cap (`R_actual = F.rate c_j cap`; avoiding the `19`-coordinate false monotonicity of comparing two separately optimized menus). Group physical large-arc sets `S` in near class `z` with `col S = 7 f + z` (`f ≥ min(first, 2)`): `menuExact` + `smallLoop` identify the small-tuple falling product at level `t`, `short_pick` (`|S| ≤ 5`) and `remains`/`group_mem` (`|S| > 5`, deleting `i` interior arcs into `bestZero`/`bestAt` on `profilesFor`) pay each pick, and summing over `i` and `f ∈ [min(first, 2), 2]` before taking `max_{h ≤ 7}` yields `HRef ≤ (upperRef q R_actual first false K)[z] / 2^{224}` via `Catalog.grid_bill`.
   - **Step 12.C (Live directional budget & marker caps)**: Prune sites with `¬supported` or `d y ≥ q` (`live y`), setting `b y = 0` off `live` (sound because no label in `Fin q` can extend when `|E| ≥ d y ≥ q`). On `live y`, `directionalBudget` supplies `budget`, while `Cert.firstAge` + `firstRate` + Step 11.B(3) supply `markers` and `number`. Applying `discountedMass` yields the exact factorized bound `∏_{t ∈ A} H_t · fee · ∏_{t ∈ R} H_t · ∏_y max(p_y - d_y, 0) / 2048`.

---

### 3.4 Census `6.2.2.13` — Exact Local Rows, Concrete `Ledgers`, and `BookTests`

1. **Exact Lean obligation (`LedgerProof.{rows, paid}` + `BookTests` in `Uniform2752InteriorJointLedger.lean:45–63, 82–86`)**:
   Construct concrete `L : Ledgers` and prove:
   - **`PhysicalTests`** (`Uniform2752InteriorJointLiveRows.lean:16–23`) on every `fixedLive` trace state `(b, s)`:
     - At `b ≠ c.2.2 / 4`: `∃ v, RowCost S c (Dated.envelope needs live) b s (addr b s).change v ∧ ∀ y, g.w b s y ≤ scale b s.2.2.1.val * v y`;
     - At `b = c.2.2 / 4`: for each flag `fi`, a `FirstWitness` (`Uniform2752InteriorJointFirstDispatch.lean:29–46`) whose `128`-word oriented branch average satisfies `g.w b s y ≤ (256 / 257) * scale b n * ∑_{d < 13} v d y * (Dated.ageNum xs H0 H d / 2^{231})` (using `handoff = 257/256` **once**);
   - **`Dated.RawPaid c (l.data q c) needs`** (`Uniform2752InteriorJointCross.lean:59–61`): `Cross (needs b f mode n h mark) (rawFee den h mark M n)` for every block `b < 11`, flag `f`, mode `(0, plain) :: locals`, entering index `n`, exit index `h`, and mark bit `mark`;
   - **`BookTests (Dated.kernel (supplyOf L))`** (`Uniform2752InteriorNaturalRoom.lean:21–23`): `∀ k : Fin 3, ∀ q ∈ [4, 28], 257 * pairY (Dated.kernel (supplyOf L)) k q ≤ 256 * pairY bookKernel k q`.

2. **What is already proved on `40a0e93077` (`0` `sorry`s)**:
   - `jointOfLedgers`, `fixedOfLedgers` (`Uniform2752InteriorJointLedger`);
   - `liveRows` (`Uniform2752InteriorJointLiveRows`) and `firstDispatch` (`Uniform2752InteriorJointFirstDispatch`, including the one-sided `H i ≠ 0 → active` guard that handles the `246` positive-`blend` unavailable-day bands!);
   - `crossOccurrences`, `occurrencesRows` (`Uniform2752InteriorJointOccurrenceCover`) and `entryPaid` (`Uniform2752InteriorJointCross`);
   - `coreSuccess`, `coreVectors` (`Uniform2752InteriorJointCoreEmit`);
   - `freePay`, `forcedPay`, `emptyCharge` (`Uniform2752InteriorJointArrivalPay`);
   - `profileBound`, `actualIndicator`, `fibreBudget` (`Uniform2752InteriorJointProfileBound`).

3. **Closing paper proof for the remaining parametric glue (`~6–10` modules) and compact concrete `Ledgers` evaluation**:
   - **Step 13.A (Parametric `RowCost` & `FirstWitness` from `profileBound` + `freePay`/`forcedPay` + `coreVectors` + `occurrencesRows`)**:
     - Within block `b` (`n_rad = Paths.radix b`), after `6.2.2.10–12` bound the conditional draw mass by the block-factored product of slot fees `s.excluding x`, arrival site rates `(p_s - d)_+ / 2048`, and block rank expectation `vectorTest`, partition local transitions `s → y` into **core** (`c < M.k ∧ m < K.small`) and **tail** (`M.k ≤ c ∨ K.small ≤ m`).
     - *Core (`c < M.k ∧ m < K.small`)*: `profileBound` bounds the physical block sum over ordered extra-arrival dates `u` and uniform padded words `z` by the exact shared-target polynomial `trim M.after (flatMap (block M (rankToken b t) 1 c m))`. Because `coreSuccess` verifies absence of packed digit overflow (`< 2^{K.field}`) and bit-by-bit Möbius subset subtraction in `Core.masks` is borrow-free at every degree, `coreVectors` extracts the **exact rational mask counts** rounded up **once** at `Core.masks`'s `cdiv`. Applying `freePay` (when `force = 0` and `m > 0`), `forcedPay` (when `force ≠ 0`), or `emptyCharge` (`m = 0, force = 0`), together with monotonicity of `splitWith` after clearing the single free mask bit (`JointMaskSound`), bounds `(L_core(c, h, mark), R_core(c, h, mark))` componentwise by `localFee den n h mark (coreParts mk M row)` — preserving **exact `0.0` equality** on `c = h = 0` cells!
     - *Tail (`M.k ≤ c ∨ K.small ≤ m`)*: Summing disjoint left/right masks once against the unrestricted survivor polynomial `(15 + Z)^c` times arrival factors (`2^{4(c+m+forced)+4(c∸k)+17m} ∣ 2^{416}`, `m! ∣ 14!`) and applying `tailFits` + `occurrencesRows` bounds each tail occurrence `(c, m, h, r)` by `localFee den n h mark (tailParts mk M (matrixCap M) r)`.
     - *Crossed envelope (`Dated.RawPaid`)*: Define `needs b f mode n h mark` as the finite image of `(sidePair ...)` over supported states `s` with `index b s.2.2.1.val = n` (inserting `⟨0, 0⟩` so `Populated` holds trivially). Because `sumPairs P xs + sumPairs Q ys` sums nonnegative `c`-contributions across all `c` in folded bucket `n = min(c, M.k)`, every `p, q ∈ needs` satisfies `⟨p.left, q.right⟩ ≤ sumPairs P xs + sumPairs Q ys`, so `crossOccurrences` discharges `Cross` (`RawPaid`) and `RowCost.paid` simultaneously!
     - *First-block `128`-word split (`b = c.2.2 / 4`)*: Conditioning on turn `j`'s target bit merely permutes the next `6` oriented discrepancy bits `w[0..5]`, and the independent helper choice bit `w[6]` splits the all-false branch `1/2 + 1/2` between code `0` and forced code `7 + z`. Grouping the `128` words by emitted code `d < 13` produces exact `Dated.ageNum xs H0 H d / 2^{231}` weights; dividing outgoing first-block weights by `handoff = 257/256` constructs `FirstWitness`, and `firstDispatch` + `liveRows` conclude `Dispatch`.
   - **Step 13.B (Compact Concrete `Ledgers` & `BookTests` Architecture for the `32` MiB / `34,500` s Gates)**:
     - Do **not** materialize `9,704` unpacked matrix tables as literal Lean ASTs (nor keep a shard-wide association-list cache, which `JointLedgerPilot2752.md` measured at `36.5M` key comparisons on just `100` bands).
     - Instead, compute `L k q c prev : Ledger` in Lean directly from the compact `Uniform2752InteriorBandRates.rates` + `Uniform2752InteriorBandMatrix.matrix` evaluator **with per-band cache reset** (retaining `2,579 / 2,850 = 90.5%` of intra-band operator reuse while capping cache scans at `~10` comparisons/call), shard `RawPaid` + `BookTests` across **`75` per-`(k, q)` kernel modules** (one per `(k, q) ∈ Fin 3 × {4..28}`, each with `set_option Elab.async false`, `~50–241` bands/module), and pack under `ReaderPack41` Mode `S2` (`skipKernelTC = true` during 2-CPU build, single serial check in `comparator`).
     - **Estimated incremental footprint beyond `40a0e93077`**:
       - Parametric closing glue (`Steps 10.A–C, 11.A–C, 12.A–C, 13.A`): **`17–30` modules, `65,000–135,000` raw B, `60–140` s serial replay (estimated)** (`~3.1–4.5` KB and `~3.3–4.7` s/module calibrated from `JointRowProgress2752.md`'s measured `3,135` B/file across 24 `Joint*` modules).
       - Concrete 75-pair `Ledgers` + `RawPaid` + `BookTests` shards (`Step 13.B`): **`76–80` small driver modules, `90,000–220,000` raw B (estimated)**; kernel replay time should be benchmarked on **1 single pair (`k=0, q=21`, `241` bands) in the Linux VM first** before generating all 75 shards (estimated **`300–1,200` s** total 1-CPU replay if computed via per-band-reset `decide +kernel`, well within Row 8's `300–1,000` s arithmetic certificate allowance in `TimeBudget2752.md`).

---

## 4. Mandatory `6.2.2.13` Design Rules and `16`-Module Closing Glue Plan (`M1–M16`)

### 4.1 Hard Design Rules Enforced by Exact-Zero Ties (`6.2.2.13` & `6.2.2.12`)

1. **Rule R1 — Zero local upward rounding before `Core.masks`'s single integer `cdiv`**:
   - Core cells achieve **exact equality (`lhs == rhs`, `0.0` slack)** on both unchanged empty cells (`92` ties/band at `u = 16, j = 1`) and forced-day cells (`8` ties at `u = 32, q = 28, j = 7, b = 2, force = 2, c = h = 0`), and `4.07e-99` relative slack on positive-token core cells (`u = 16, q = 28, b = 0, c = 21, h = 2`). Keep block rank/word probabilities as exact rationals (`profileBound` + borrow-free Möbius subset subtraction in `Core.masks`) up to the single upward `cdiv` in `Core.masks`.
2. **Rule R2 — Discharge `Cross` (`Dated.RawPaid`) via summed `c`-demands (`crossOccurrences`), never unmerged maxima**:
   - Across `2,896` folded entrance keys in `WideRows`, `298` strictly require independent left/right `c`-maximizers (`max_c L + max_c R > max_c (L + R)`). Bounding `⟨p.left, q.right⟩` by `sumPairs P_core xs + sumPairs Q_tail ys` (`crossOccurrences`) dominates all crossed `(c_L, c_R)` pairs simultaneously without losing core exactness (since folding occurs only for `c ≥ M.k`, where tail slack is `0.141–0.592`).
3. **Rule R3 — Spend `handoff = 257/256` exactly once (on outgoing weights of the first block `b = c.2.2 / 4`)**:
   - Divide `w` by `257/256` only in `FirstWitness` (`b = c.2.2 / 4`); all `10` non-first blocks (`b ≠ c.2.2 / 4`) must use unscaled `RowCost` (`scale b n * v y`).
4. **Rule R4 — Diagonal first-rate menu `R_actual = F.rate c_j cap` and one-sided `H i ≠ 0` forced-code offer**:
   - Pick `menuAt q (F.rate c_j cap)` per trace entering count `c_j` (endpoint-only `R'` misses `19 / 19,425` separately optimized coordinates), and require forced-operation availability in `FirstWitness.active` **only** when physical age mass `H i ≠ 0` (handling the `246 / 9,704` bands where `upperRef` / `blend` is positive on an unavailable early forced day).

### 4.2 Module-by-Module Glue Specification Beyond `40a0e93077` (`16` Parametric Modules, Range `14–20`)

All `16` parametric modules build directly on `origin/bramcohen/astra-w23-m1-joint` (`40a0e930774ef0b0c2e410d781ad5c66fb813493`). Estimated parametric footprint: **`14–20` modules (`16` nominal), `50,000–90,000` raw B, `50–110` s 1-CPU kernel replay** (calibrated from `3,135` B/file measured across 24 `Joint*` modules on `40a0e93077`).

| ID | Census | Proposed module (`src/Uniform2752InteriorJoint*.lean`) | Key `40a0e93077` imports | Target theorem / obligation discharged | Suggested owner |
|---|---|---|---|---|---|
| **`M1`** | `6.2.2.11` | `...RoleExclusions` | `ExtraExclude`, `RequestAway`, `FirstIndices`, `CrossingSlot` | 5-role prefix-computable excluded set `E` with `d y ≤ E.card` & `agrees`-extension avoidance | **`neon-1`** |
| **`M2`** | `6.2.2.11` | `...ExitBudget` | `M1`, `LatestRank`, `ExitInterval` | `movedLatest` $\implies$ `D.Linked` (`linked_of_last`) & short-edge excess sum `∑ l, exits l ≤ A` | **`neon-1`** |
| **`M3`** | `6.2.2.11` | `...HistoryPrefix` | `M2`, `InteriorHistoryMatch` | Closed `physicalPrefix : D.Prefix b` instance via `Histories.nonhead_at` + `forced_at` | **`neon-1`** |
| **`M4`** | `6.2.2.12` | `...EarlyUnique` | `InteriorBandPricedSel`, `Polynomial` | Fuel-20 `msort`/`resolve` strict key order $\implies$ `earlyCoeff ≤ Sieve.Later.coeff` | **`neon-2`** |
| **`M5`** | `6.2.2.12` | `...OrdinarySel` | `M4`, `MiddleSlot`, `OuterWindows`, `SlotDiscount` | Ordinary-slot `sel`, `empty`, `cost`, `cut` hypotheses of `discountedMass` on `A ∪ R` | **`neon-2`** |
| **`M6`** | `6.2.2.12` | `...NontripleCatalog` | `FrontRead`, `SievePrice`, `InteriorBandCatalogPayment` | Physical nontriple `Catalog.grid_bill ≤ (upperRef q R_actual first false K)[z] / 2^{224}` | **`neon-2`** |
| **`M7`** | `6.2.2.12` | `...FirstPayment` | `M6`, `TripleRow` | Unified `triple` (`tripleRow`) + `nontriple` (`M6`) `f.Payment L R triple fee (firstPrice ...)` | **`neon-2`** |
| **`M8`** | `6.2.2.12` | `...StagedBound` | `M3`, `M5`, `M7`, `LiveTransport`, `DiscountedMass` | Instantiates `directionalBudget` + `firstAge`/`firstRate` + `M3`/`M5`/`M7` into `discountedMass` | **`neon-2`** |
| **`M9`** | `6.2.2.10` | `...RecordEncoder` | `SliceImage`, `CompulsorySplit`, `OrderAverage` | `OuterKey`, dependent `Ω v`, `enc`, and first-injection `recover` $\implies$ fiber multiplicity `≤ 1` | **`neon-1`** |
| **`M10`** | `6.2.2.10` | `...FibreIntervals` | `M9`, `WordCover`, `IntervalMean`, `RankProduct` | Per-label `[0, 45)` `Intervals.sep` + `ownerCancel` + 11-block `rankProduct` factorization | **`neon-1`** |
| **`M11`** | `6.2.2.10` | `...FibrePaid` | `M8`, `M10`, `FlagProjection`, `Bits` | Fallback-normalized `Histories` on `Ω v` + `meanPaid` + accepted-column `orderedCount` sum | **`neon-1`** |
| **`M12`** | `6.2.2.10` | `...ProductProof` | `M11`, `Floor`, `Pinned`, `Dark` | `PinnedTests` $\leftrightarrow$ `quoteFloor` + `noDark` $\implies$ `LedgerProof.dark` & `LedgerProof.product` | **`neon-1`** |
| **`M13`** | `6.2.2.13` | `...CoreRowPay` | `ProfileBound`, `CoreEmit`, `ArrivalPay`, `MaskSound` | `profileBound` + `coreVectors` + `freePay`/`forcedPay`/`emptyCharge` $\implies$ core `Fits` (Rule R1) | **`neon-3`** |
| **`M14`** | `6.2.2.13` | `...CrossedRowCost` | `M13`, `OccurrenceCover`, `Mode` | Core `M13` + `tailFits`/`occurrencesRows` $\implies$ `crossOccurrences` (`Dated.RawPaid`, Rule R2) & ordinary `RowCost` | **`neon-3`** |
| **`M15`** | `6.2.2.13` | `...FirstBlockRow` | `M14`, `FirstDispatch`, `LiveRows` | `128`-word `ageNum` split + single `257/256` `handoff` (Rule R3/R4) $\implies$ `FirstWitness` & `liveRows` (`LedgerProof.rows`) | **`neon-3`** |
| **`M16`** | `6.2.2.13` | `...LedgerClose` | `M12`, `M15`, `Ledger` | `ledgerTests_of_certs` reducing `jointOfLedgers` (`LowInputs.joint`) to the `75` per-`(k, q)` finite `Cert`/`coreSuccess`/`BookTests` checks | **`neon-3`** |

### 4.3 Concrete `75`-Pair Certificate Step (After `M16`)

- **Owner**: **`neon-3`** (generator + 1-pair Linux VM timing pilot first, before emitting all `75` shards).
- **Pilot first**: Emit a single pair shard (`Uniform2752InteriorJointPair0_21Check.lean`, width `16`, load `21`, `241` selected bands, `set_option Elab.async false`, per-band matrix cache reset) and measure 1-CPU sync build + replay time and RSS in the Linux VM before generating all `75` `(k, q)` shards (`90,000–220,000` raw B, `300–1,200` s 1-CPU replay estimated).
