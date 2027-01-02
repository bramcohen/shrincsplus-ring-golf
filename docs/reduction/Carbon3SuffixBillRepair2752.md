# R.13.3 Four Suffix Obligations — Counted-Fee & Visible-Mark Discharge Design (`RL-22`)

- **Agent**: `carbon-3` (`worker-c3`)
- **Ready-list item**: `RL-22` (`R.13.3` four suffix obligations: `h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`)
- **Target module**: `src/ReaderInstalledSuffixBill2752.lean` on `origin/bramcohen/bundle-0101e` (`9b2adca025`, incorporating `neon-2`'s `paidBase` migration `36b516c7e1` and compatible with `g6m42/rl05` @ `6948d4ff04` and `g6m42/cert-asm:src/Uniform2752CertificateReader.lean`)
- **Upstream paper sources**: `g6r7` PR `#580` (`ReaderDeskFloor2752.md` @ `cf24d8e4a7`), PR `#587` (`ReaderC2Repair2752.md` @ `08db0169e2`), PR `#597` (`ReaderC2Count2752.md` @ `7daa6149cb`), and `astra-w23` `Uniform2752NonceMarkRoute` / `Uniform2752NonceMarkTest` / `Uniform2752NonceMarkBill` / `Uniform2752NonceTightRoute` / `Uniform2752NonceTightTotal` (`4647325d2a`)
- **Executable replay**: `python3 tools/replay_notes.py Carbon3SuffixBillRepair2752` (`docs/reduction/scripts/Carbon3SuffixBillRepair2752.py`)

---

## 1. Executive Summary of the Four `R.13.3` Discharges

In `src/ReaderInstalledSuffixBill2752.lean` (`36b516c7e1` / `9b2adca025`), `ConcreteDirectSpec` and `remainingReaderHypotheses_of_winner` leave four `R.13.3` suffix fields open: `h_usable_tag`, `h_η_off`, `h_suffix_fee`, and `h_suffix_hit`. Two of them (`h_usable_tag` and `h_η_off`) are **discharged unconditionally (`0` open premises)** from existing `ConcretePopulationSpec` fields and usable-support clamping; the other two (`h_suffix_fee` and `h_suffix_hit`) are **discharged from `g6r7` `#587` / `#597`'s common priced row-7 counted-fee and visible-mark data** (with an unconditional installed-walk charged-packet upper bound and a prefix-replay corollary):

| Old `R.13.3` field | Status after `RL-22` | Exact theorem in `ReaderInstalledSuffixBill2752` | Remaining open premises |
|---|---|---|---|
| `h_usable_tag` (`D8`) | **Eliminated (`0` premises)** | `usable_tag_of_spec` / `gridTag_eq_none_iff_unusable` | **None (`0`)** — proved unconditionally from `S.freshRowCount`, `tag_total`, `S.same'`, `S.hdead`, and `countDead`. |
| `h_η_off` (`D1a`) | **Eliminated (`0` premises)** | `usableEta_idle` + `usableEta_eq_of_usable` | **None (`0`)** — `remainingReaderHypotheses_of_spec` passes `η := usableEta S.B.usable spec.η_ev` (`S.B.usable ω ∧ spec.η_ev ω a' s'`), which vanishes off-tag by `usable_tag_of_spec` and equals `spec.η_ev` on `{ω // S.B.usable ω}` so `h_machine` is unchanged. |
| `h_suffix_fee` (`D1b`) | **Reduced to `#587`/`#597` counted-ask bound** | `installed_rowFee_le_chargedCount` (`0` premises) + `posterior_rateSum_eq_chargedCount` (`Row7PricedProj`) | `h_row7_proj : Row7PricedProj proj` and `h_charged_count : installedChargedAsks.card ≤ posteriorChargedAsks.card` (or `#587`'s weaker `budgetLHS ≤ posteriorChargedAsks.card * floorQ`; closed under prefix ask/cache replay by `chargedCount_le_of_prefixReplay`). |
| `h_suffix_hit` (`D1c`) | **Reduced to `#587` visible-target clause** | `posterior_marked_of_visibleTarget` (`Row7PricedProj`) | `h_row7_proj : Row7PricedProj proj` and `h_visible_mark : η_ev → signal g C ∨ ∃ j k, route (v (idx j)) = .inr k ∧ target (b, k) (u.2.2 (idx j))` (no balance side-condition, no per-copy existential desk). |

---

## 2. Theorem 1 (`usable_tag_of_spec`, `0` Open Premises) — Complete Elimination of `h_usable_tag`

### 2.1 Why `ConcretePopulationSpec` Already Forces `tagRow_fresh e ≠ none` on `fresh' e = true`

In `ReaderConcretePopulation2752.lean`, `ConcretePopulationSpec` assumes `S.hdead : ∀ e, S.fresh' e = false → S.tagRow_fresh e = none` without an explicit converse field, which led `ReaderInstalledSuffixBill2752.lean` (`D8`) to carry `h_usable_tag` as an extra hypothesis. In fact, `S.freshRowCount`, `S.same'`, and `S.hdead` **already imply the converse unconditionally**:

Let `D := domain a Q`, `hb := bank a Q`, `C := paidBase hb input`, `Ut/Us/Ub/Uo := fun _ _ => Ut₀/Us₀/Ub₀/Uo₀ hb C`, `tg := tagInputs2752 D Ut Us Ub Uo hb C sel`, `F := productFail (L2752 D) (W2752 Ut Us Ub Uo)`, and `E := Rows tg.T a D (Fin S.dk.N)`.

1. **Inhabited tag index `b₀ : tg.T.B`**:
   By `law_of_facts` applied to `paidBase_ft/fs/fb/fo hb input`, `hlaw : Laws (avgKeys nu (Experiment.original D)) F` holds. By `Uniform2752ReaderPhysical.active_exists F tg.T tg.rep_tags tg.hu tg.full hlaw`, `Nonempty tg.T.B` holds; pick `b₀ := Classical.choice (...)`.
2. **Unit mass of `tab` laws over `Starts` and `DigTab`**:
   Both `Starts` (`Message → Salt`) and `DigTab` (`Salt × Message → Option Answer`) carry `Fintype` instances (already synthesized in `Uniform2752ReaderSource.source_counts` for `ReaderAtom (Q - 2) = Starts × DigTab × Tape (Q - 2)`). For any `p : ProbComp α` with `[Fintype α]`, `ShrincsGolfCandidate.Bgs4.Ext2899.R97.ev_const p (1 : ℝ≥0∞)` gives:
   $$1 \;=\; \mathrm{expectedValue}\;p\;(\lambda\_,\,1) \;=\; \sum_{x : \alpha} \Pr[= x \mid p].$$
3. **Summing `S.freshRowCount b₀ b r H` over `(b, r, H) : tg.T.B × Starts × DigTab`**:
   - **RHS**:
     $$\sum_{b : tg.T.B} \sum_{r : \mathrm{Starts}} \sum_{H : \mathrm{DigTab}} \mathrm{castQ}(tg.T.w\;b)\,\Pr[= r \mid p_r(b)]\,\Pr[= H \mid p_H(b)] \;=\; \sum_{b : tg.T.B} \mathrm{castQ}(tg.T.w\;b) \;=\; \mathrm{castQ}\!\left(\sum_{b} tg.T.w\;b\right) \;=\; \mathrm{castQ}(1 - \mathrm{lostMass}\;F\;tg.T)$$
     by `Uniform2752ReaderTags.tag_total F tg.T tg.rep_tags tg.hu tg.full` and `0 ≤ tg.T.w b`.
   - **LHS**: Every `e ∈ univ.filter (fun e : E => (S.tagRow_fresh e).isSome)` has a unique `(b, r, H)` with `S.tagRow_fresh e = some b` and `S.obsHead_fresh e = (r, H)`. Since each fiber quotient is nonnegative in `ℚ`, `castQ` commutes with the finite triple sum, giving:
     $$\mathrm{castQ}\!\left(\frac{|\{e \in E \mid (S.\mathrm{tagRow\_fresh}\;e).\mathrm{isSome}\}|}{|E|}\right) \;=\; \mathrm{castQ}(1 - \mathrm{lostMass}\;F\;tg.T).$$
   - By `lost_small F tg.T tg.rep_tags hlaw`, `lostMass F tg.T ≤ 1 / 2^160 ≤ 1`, so `0 ≤ 1 - lostMass F tg.T`. Applying `ENNReal.toReal` (`ENNReal.toReal_ofReal`) and multiplying by `(|E| : ℚ) ≠ 0` (`S.hRows`) yields:
     $$(\,|\{e \in E \mid (S.\mathrm{tagRow\_fresh}\;e).\mathrm{isSome}\}| : \mathbb{Q}\,) \;=\; (1 - \mathrm{lostMass}\;F\;tg.T)\cdot |E|.$$
4. **Cardinality of `{e ∈ E | S.fresh' e = true}`**:
   - Reindexing by the permutation `π' := matchedPerm2752 F tg.T a D (Fin S.dk.N) S.fresh' S.same'` using `(matchedPerm2752_spec ...).2` (`S.fresh' (π' e) = oldEligible F tg.T a D (Fin S.dk.N) e`) gives:
     $$|\{e \in E \mid S.\mathrm{fresh'}\;e = \mathrm{true}\}| \;=\; |\{e \in E \mid \mathrm{oldEligible}\;F\;tg.T\;a\;D\;(\mathrm{Fin}\;S.dk.N)\;e = \mathrm{true}\}|.$$
   - By `SignLogInstalledGridCount2752.countDead` on `E = Tickets tg.T.p × Pool a D (Fin S.dk.N)` with `leaves_one tg.T tg.rep_tags`:
     $$(\,|\{e \in E \mid \mathrm{oldEligible}\;\dots\;e = \mathrm{false}\}| : \mathbb{Q}\,) \;=\; \mathrm{lostMass}\;F\;tg.T \cdot |E|.$$
   - Subtracting from `|E|` (`Finset.filter_card_add_filter_neg_card_eq_card`) gives:
     $$(\,|\{e \in E \mid S.\mathrm{fresh'}\;e = \mathrm{true}\}| : \mathbb{Q}\,) \;=\; (1 - \mathrm{lostMass}\;F\;tg.T)\cdot |E|.$$
5. **Subset + Equal Cardinality ⇒ Exact Equality**:
   By contrapositive of `S.hdead`, `{e ∈ E | (S.tagRow_fresh e).isSome} ⊆ {e ∈ E | S.fresh' e = true}`. Since both `Finset`s have identical `ℕ` cardinality (`Nat.cast_injective (R := ℚ)`), `Finset.eq_of_subset_of_card_le` proves they are equal:
   $$\forall e : E,\quad (S.\mathrm{tagRow\_fresh}\;e = \mathrm{none}) \;\Longleftrightarrow\; (S.\mathrm{fresh'}\;e = \mathrm{false}).$$
6. **Conclusion on `PairGrid (S.P.space (Q - 6))`**:
   For `i : PairGrid (S.P.space (Q - 6))` and `e₀ := gridRow tg.T a D Q (Fin S.dk.N) S.P i.1`, `gridTag ... S.tagRow i = S.tagRow_fresh (π' e₀)`. Thus `gridTag ... S.tagRow i = none` implies `S.fresh' (π' e₀) = false`, so by `(matchedPerm2752_spec ... e₀).2`, `oldEligible ... e₀ = false`, which is definitionally `¬ S.B.usable i.1`. Combining with `S.idle_of_unusable` gives the exact iff:
   ```lean
   theorem gridTag_eq_none_iff_unusable
       (S : ConcretePopulationSpec a Q input sel panels)
       (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :
       letI : Nonempty (Fin S.dk.N) := S.neFin
       gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none ↔ ¬ S.B.usable i.1
   ```

---

## 3. Theorem 2 (`usableEta`, `0` Open Premises) — Complete Elimination of `h_η_off`

Define on `Ω := S.P.space (Q - 6)`:
```lean
def usableEta {Ω : Type} (Us : Ω → Prop) (η_ev : Ω → Half → Half → Prop)
    (ω : Ω) (a' s' : Half) : Prop :=
  Us ω ∧ η_ev ω a' s'
```
In `remainingReaderHypotheses_of_spec`, pass `η := usableEta S.B.usable spec.η_ev`:
1. **Off-tag vanishing (`idle`, `0` premises)**:
   Whenever `hnone : gridTag ... S.tagRow i = none`, Theorem 1 (`usable_tag_of_spec`) gives `hnu : ¬ S.B.usable i.1`. Then `¬ usableEta S.B.usable spec.η_ev i.1 i.2.1 i.2.2` holds immediately (`fun h => hnu h.1`), so `ind (usableEta ...) = 0`, `installedFee` (or `budgetLHS`) is `0` via `dif_neg hnu`, and `idle` closes with **zero hypotheses on `spec.η_ev`**.
2. **Usable-subtype identity (`h_machine`, `so`, `signal` unchanged)**:
   In `ConcreteDirectSpec.h_machine` and `relChoice`, `ω` has subtype `{ω // S.B.usable ω}`, so `ω.2 : S.B.usable ω.1` holds. Hence:
   ```lean
   theorem usableEta_eq_of_usable {Ω : Type} {Us : Ω → Prop}
       (η_ev : Ω → Half → Half → Prop) (ω : {ω // Us ω}) (a' s' : Half) :
       usableEta Us η_ev ω.1 a' s' = η_ev ω.1 a' s' :=
     propext ⟨And.right, fun h => ⟨ω.2, h⟩⟩
   ```
   Rewriting by `usableEta_eq_of_usable` inside `relChoice` feeds `spec.h_machine ω a' s'` verbatim without altering `h_machine`'s type.
3. **On-tag `hη`**:
   When `htag : gridTag ... S.tagRow i = some b` and `hη : usableEta S.B.usable spec.η_ev i.1 i.2.1 i.2.2`, both `hη.1 : S.B.usable i.1` and `hη.2 : spec.η_ev i.1 i.2.1 i.2.2` are immediately available.

---

## 4. Theorem 3 (`installed_rowFee_le_chargedCount`, `#597` §1, `0` Open Premises) — Installed Charged-Packet Bound

### 4.1 Installed Charged-Ask Set `A₀(S, ω)` Without Upper-Shape Assumptions

Following `g6r7` `#597` (`ReaderC2Count2752.md` §1), for `ω : {ω : S.P.space (Q - 6) // S.B.usable ω}` and `GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back`, define:
```lean
def isChargedSnap {sz : Sizes} {K : Type} : Snapshot sz K → Bool
  | some ((.ask q _, es), _) => !(frame q).isSome && (decide (q = starQuery) || !(cached q es).isSome)
  | _ => false

def installedChargedAsks
    (S : ConcretePopulationSpec a Q input sel panels)
    (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) : Finset (Fin (Q - 6)) :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  let snaps := states (S.B.labels ω) (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (Q - 6)
  univ.filter fun t : Fin (Q - 6) => isChargedSnap (snaps t) = true
```

### 4.2 All Six Non-`none` Branches of `r6Kind` Lie in `installedChargedAsks` (`0` Open Premises)

Helper lemma `unframed_of_low_ne_three`: for any `q : Query`, if `q.2.toNat % 256 ≠ 3`, then `frame q = none`.
*Proof*: If `frame q = some (r, m)`, then `frame_eq.mp` gives `msg r m = q`, and `ReaderInstalledMessage2752.msg_low m r` gives `(msg r m).2.toNat % 256 = 3`, contradiction.

Now inspect `LiveFees.r6Kind S.B GD ω t.val = some k` (`t : Fin (Q - 6)`):
1. **`.seed` (`First (snaps t)`)**: `snaps t = some ((.ask q _, es), rel)` with `Form q` and `cached q es = none`. By `Uniform2752PlayerPathPolicy.unframed`, `Form q → frame q = none`. Thus `isChargedSnap (snaps t) = true`.
2. **`.suffix` (`Star ... t.val`)**: `Run ... t.val = ((.ask starQuery _, es), rel)`. Since `starQuery = padding = ⟨0, 255⟩` (`starQuery.2.toNat % 256 = 255 ≠ 3`, `padding_unframed`), `frame starQuery = none` and `decide (starQuery = starQuery) = true`. Thus `isChargedSnap (snaps t) = true`.
3. **`.middle` (`HitMid ... t.val`)**: `Run ... t.val = ((.ask q _, es), rel)` with `cached q es = none` and `(GD.M ω).decode q = some r`. By contrapositive of `ReaderUpperCells2752.mdecode_none`, `q.2.toNat % 256 = 231 ≠ 3`, so `frame q = none`.
4. **`.deep` (`DeepEvent ... t.val`)**: `Run ... t.val = ((.ask q _, es), rel)` with `cached q es = none` and `deepAt (GD.Δ ω) q = some c`. By `deepAt_some` and `deep_low c`, `q.2.toNat % 256 = 231 ≠ 3`, so `frame q = none`.
5. **`.low` (`HitDQ ... t.val`)**: Either `DeepEvent` (case 4) or `Run ... t.val = ((.ask q _, es), rel)` with `cached q es = none` and `(GD.Q ω).decode q = some r`. By contrapositive of `ReaderUpperCells2752.qdecode_none`, `q.2.toNat % 256 = 231 ≠ 3`, so `frame q = none`.
6. **`.upperS` (`HitUp ... t.val`)**: `Run ... t.val = ((.ask q _, es), rel)` with `cached q es = none` and `q ∈ (GD.U ω).cells`. Unfolding `GD.U ω` via `WalkGates.installedGridData` (`((installedDraw S.rows Q (sites a Q) S.back).gate ω 0 0).U`), `SignedRow.gateFields` (`ReaderInstalledRunGrid2752.lean:82`), and `Menu.upper` (`ReaderInstalledOrdinary2752.lean:68`) gives:
   $$GD.U\;\omega \;=\; \mathrm{Physical.upperData}\;(\mathrm{Physical.actualUpper}\;d_{\mathrm{menu}}.\mathrm{keep})\;(d_{\mathrm{menu}}.\mathrm{rawUpper}\;h).$$
   By `Uniform2752ReaderPhysicalCells.upper_low`, `q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4`, so `q.2.toNat % 256 ≠ 3` and `frame q = none`. *(Note, as flagged in `#597`: `UpShape` alone would NOT suffice because `Shape` admits low byte `3`; using `actualUpper` + `Physical.upper_low` avoids any extra upper-shape hypothesis.)*

### 4.3 Pointwise and Summed Installed Fee Sandwich (`0` Open Premises)

For every `t : Fin (Q - 6)`:
- If `r6Kind S.B GD ω t.val = none`, then `r6Row S.B GD ω t.val = 0` and `(actionTable2752 0).fee = 0`.
- If `r6Kind S.B GD ω t.val = some k`, then `t ∈ installedChargedAsks S ω` by §4.2, and `(actionTable2752 (r6Row S.B GD ω t.val)).fee = (actionTable2752 k.row).fee ≤ floorQ` by `(MarkCapacity.table_bounds k.row).2.1` (`Uniform2752NonceTightRoute.lean:34`).

Summing over `Fin (Q - 6)` (`Fin.sum_univ_eq_sum_range`) and chaining with `LiveFees.installed_budget` (`ReaderInstalledLiveFees2752.lean:212`) gives unconditionally:
```lean
theorem installed_rowFee_le_chargedCount
    (S : ConcretePopulationSpec a Q input sel panels)
    (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    rowFee (LiveFees.r6Row S.B GD ω) (Q - 6) ≤
      ((installedChargedAsks S ω).card : ℚ) * floorQ
```
and therefore for every `(ω, a', s')` with `hu : S.B.usable ω`:
$$\text{budgetLHS}(S, \omega, a', s') \;\le\; \mathrm{LiveFees.installedFee}\;S.B\;GD\;\omega\;a'\;s' \;\le\; (|\mathrm{installedChargedAsks}\;S\;\langle\omega, hu\rangle| : \mathbb{Q})\cdot \mathrm{floorQ}.$$

---

## 5. Theorem 4 (`#587` Counted-Fee & Visible-Mark Theorems on Posterior `erun`)

### 5.1 Common Priced Row-7 Desk Predicate (`Row7PricedProj`)

Following `g6r7` `#580` and `#587`, fix one common row-7 priced desk condition on `proj : TagLeafProjection B` (independent of copy `i`, fallback `b₀`, and halves `(a', s')`):
```lean
def Row7PricedProj {B : Type} (proj : TagLeafProjection B) : Prop :=
  ∀ (b : B) (es : List (ReaderService.Entry images2752.sizes)) (q : Query),
    let bid := (proj.desk b).bid es q
    bid.row = 7 ∧ bid.active = true ∧ ReaderService.MarkCapacity.FitsRow 7 bid.target
```
*(Exact row-7 target capacity: `FitsRow 7 T` holds whenever `|{w : Answer | T w}| ≤ 2^256 * physicalCap 7` with `physicalCap 7 = (((2^64 + 134) / 135 : ℕ) : ℚ) / 2^185 ≤ rateV`, allowing up to `2^71 * ⌈2^64 / 135⌉ = 2^71 * 136,642,548,694,144,827 = 322,638,096,043,556,469,568,787,138,910,193,975,296` distinct 256-bit answers per visible key `(b, es, q)`.)*

Under `hproj : Row7PricedProj proj`, for every tag `b`:
`proj.desk b` is definitionally equal to `MarkCapacity.install (proj.desk b) (fun _ => 7) (fun k => ((proj.desk b).bid k.1 k.2).target)` (by `Bid` extensionality from `bid.row = 7` and `bid.active = true`), and `MarkCapacity.Admissible (fun _ => 7) (fun k => ((proj.desk b).bid k.1 k.2).target)` holds by `(hproj b k.1 k.2).2.2`.

### 5.2 Posterior Charged-Ask Equality (`posterior_rateSum_eq_chargedCount`)

For any `s : ServiceTag (Q - 2)`, `g : Game Answer`, `u : ReaderAtom (Q - 2)`, define the posterior charged-ask set `A` of `#587`:
```lean
def posteriorChargedAsks {q : ℕ} (s : ServiceTag q) (g : Game Answer) (u : ReaderAtom q) :
    Finset (Fin (q - 4)) :=
  let v := s.launches u.2.2 (s.cleanCore g u)
  univ.filter fun j : Fin (q - 4) => isChargedSnap (v (ReaderCharge.Suffix.idx j)) = true
```
Check `MarkCapacity.routedFee (fun _ => 7) (MarkCapacity.route snap)` on every `snap : MarkCapacity.Snap images2752.sizes`:
- `snap = none` → `route = .inl 11`, `fee = 0`, `isChargedSnap = false`.
- `snap = some ((.sign _ _, _), _)` or `some ((.done _, _), _)` → `route = .inl 0`, `fee = 0`, `isChargedSnap = false`. *(Handles `#597`'s `done`-root tree with zero padding ticks and empty suffix `q = 4` cleanly.)*
- `snap = some ((.ask q _, es), _)`:
  * `(frame q).isSome = true` → `route = .inl 0`, `fee = 0`, `isChargedSnap = false`.
  * `(frame q).isSome = false`, `q = padding` (`= starQuery` by `rfl`) → `route = .inl 6`, `fee = floorQ`, `isChargedSnap = true`.
  * `(frame q).isSome = false`, `q ≠ padding`, `(cached q es).isSome = true` → `route = .inl 0`, `fee = 0`, `isChargedSnap = false`.
  * `(frame q).isSome = false`, `q ≠ padding`, `(cached q es).isSome = false`, `Form q` → `route = .inl 6`, `fee = floorQ`, `isChargedSnap = true`.
  * `(frame q).isSome = false`, `q ≠ padding`, `(cached q es).isSome = false`, `¬ Form q` → `route = .inr ((Panel.strip es).map unpackEntry, q)`, `fee = (actionTable2752 7).fee = floorQ`, `isChargedSnap = true`.

Hence for every `snap`:
$$\mathrm{MarkCapacity.routedFee}\;(\lambda\_,\,7)\;(\mathrm{MarkCapacity.route}\;\mathrm{snap}) \;=\; \begin{cases}\mathrm{floorQ} & \text{if }\mathrm{isChargedSnap}\;\mathrm{snap} = \mathrm{true},\\ 0 & \text{otherwise.}\end{cases}$$
Applying `MarkCapacity.fee_at` (`Uniform2752NonceTightRoute.lean:55`) and summing over `j : Fin ((Q - 2) - 4)` yields **exact equality**:
```lean
theorem posterior_rateSum_eq_chargedCount
    {B : Type} (proj : TagLeafProjection B) (hproj : Row7PricedProj proj)
    (b : B) (g : Game Answer) (u : ReaderCharge.ReaderAtom (Q - 2)) :
    let s := ((proj.leaf b).physical).tag (machinePrograms images2752) a (Q - 2)
    ((posteriorChargedAsks s g u).card : ℚ) * floorQ = s.rateSum g u
```

### 5.3 Posterior Visible-Mark Coverage (`posterior_marked_of_visibleTarget`)

Because `(actionTable2752 7).k = 1 ≤ e + 1` (`Nat.succ_pos e`) holds for **every** natural balance `e : ℕ`, `MarkCapacity.Available (fun _ => 7) snap e k` simplifies unconditionally to `MarkCapacity.route snap = .inr k` (eliminating `funds` completely!). By `ReaderLeaf.mark_iff` (`Uniform2752NonceMarkBill.lean:51`) and `MarkCapacity.suffix_iff` (`Uniform2752NonceMarkTest.lean:87`):
```lean
theorem posterior_marked_of_visibleTarget
    {B : Type} (proj : TagLeafProjection B) (hproj : Row7PricedProj proj)
    (b : B) (g : Game Answer) (u : ReaderCharge.ReaderAtom (Q - 2))
    (hcov :
      let s := ((proj.leaf b).physical).tag (machinePrograms images2752) a (Q - 2)
      signal g (s.terminalCore g u) ∨
        ∃ (j : Fin ((Q - 2) - 4)) (k : ReaderCharge.ReaderLeaf.DeskKey),
          ReaderService.MarkCapacity.route
            (s.launches u.2.2 (s.cleanCore g u) (ReaderCharge.Suffix.idx j)) = .inr k ∧
          ((proj.desk b).bid k.1 k.2).target (u.2.2 (ReaderCharge.Suffix.idx j))) :
    (((proj.leaf b).physical).tag (machinePrograms images2752) a (Q - 2)).marked g u
```

### 5.4 Prefix-Replay Charged-Count Injection (`chargedCount_le_of_prefixReplay`, `#597` §1)

By `PhysicalTag.at_suffix` (`Uniform2752ReaderClock.lean:47`), at `q = Q - 2` (`4 ≤ Q - 2` from `380724 ≤ Q`, and `(Q - 2) - 4 = Q - 6`), for every `t : Fin (Q - 6)` and `j : Fin ((Q - 2) - 4) := ⟨t.val, by omega⟩`:
$$s.\mathrm{launches}\;u.2.2\;(s.\mathrm{cleanCore}\;g\;u)\;(\mathrm{Suffix.idx}\;j) \;=\; \mathrm{observe}\;(\mathrm{session}\;o\;(proj.\mathrm{desk}\;b).\mathrm{back}\;w_t.1,\;w_t.2)$$
where `o := opening (config g) u.1 u.2.1` and `w_t := ((((proj.desk b).panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)).machine ((proj.panels D tg.T b).tree (machinePrograms images2752) a (Q - 2))).run Desk.labels t.val`.
By `ReaderService.cache_short` (`Uniform2752ReaderSeedBid.lean:31`), whenever `q ≠ padding`, `cached q (history o back es) = cached q es`, while `q = padding` (`= starQuery`) and `frame q` depend only on `q`. Therefore:
$$\mathrm{isChargedSnap}\;(\mathrm{observe}\;(\mathrm{session}\;o\;\mathrm{back}\;w_t.1,\;w_t.2)) \;=\; \mathrm{isChargedSnap}\;(\mathrm{observe}\;w_t).$$
Consequently, if at every `t ∈ installedChargedAsks S ⟨i.1, hu⟩` the posterior walk `w_t` is an ask with the same query and cache-miss status as `Run (gridServiceP GD.Δ S.B.suffix ⟨i.1, hu⟩) (S.B.tree ⟨i.1, hu⟩) (S.B.labels ⟨i.1, hu⟩) t.val` (in particular, if `w_t = Run ... t.val` on `0 .. Q - 6`, as supplied by `Uniform2752NonceVisibleInputs.installed_visible_source`), then `t ↦ ⟨t.val, by omega⟩` injects `installedChargedAsks S ⟨i.1, hu⟩` into `posteriorChargedAsks s g u`, proving:
$$|\mathrm{installedChargedAsks}\;S\;\langle i.1, hu\rangle| \;\le\; |\mathrm{posteriorChargedAsks}\;s\;g\;u|.$$

---

## 6. Exact Lean Interface Update in `src/ReaderInstalledSuffixBill2752.lean`

### 6.1 Imports & Downstream Compatibility

- Add `import Uniform2752NonceTightRoute` (already built on `bundle-0101e`; brings `Uniform2752NonceMarkTest`, `Uniform2752NonceMarkRoute`, `Uniform2752NonceMarkCapacity`, `Uniform2752NonceSixBill`, `MarkCapacity.route`, `MarkCapacity.table_bounds`, `MarkCapacity.fee_at`, `MarkCapacity.suffix_iff`, `ReaderLeaf.mark_iff`).
- Check downstream callers on `bundle-0101e` and `g6m42/cert-asm`:
  * On `bundle-0101e` (`9b2adca025`): `ReaderInstalledSuffixBill2752` has **0 external importers** (`git grep` verified).
  * On `g6m42/cert-asm:src/Uniform2752CertificateReader.lean`: `certificate_issued` accesses only `spec.h_issued`; `certificate_bounds` passes `spec` directly to `remainingReaderHypotheses_of_spec`; `certificate_transfer_of_spec` uses only `S.transfer`. None of them reference the 4 old suffix field names.
  * Incorporate `g6m42/rl05` (`6948d4ff04`, `#636`) improvements in the same file: split dependent existential binders in `h_machine`, and export `winnerIssuedInput`, `winnerDirectSpec`, `winnerDirectSpecOfRelease`, and `remainingReaderHypotheses_of_winner` so `RL-05` and `RL-22` merge cleanly with zero conflict!

### 6.2 Replacement Fields in `ConcreteDirectSpec` (vs Old 4 Fields)

Remove `h_usable_tag`, `h_η_off`, `h_suffix_fee`, and `h_suffix_hit` from `ConcreteDirectSpec` (and from `winnerDirectSpec` / `winnerDirectSpecOfRelease` / `remainingReaderHypotheses_of_winner`), replacing them with `#587` / `#597`'s three counted-fee / visible-mark fields:
1. `h_row7_proj : Row7PricedProj proj`
2. `h_charged_count : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) (hu : S.B.usable i.1), ... → gridTag ... i = some b → (installedChargedAsks S ⟨i.1, hu⟩).card ≤ (posteriorChargedAsks s g u).card`
   *(Note: we also provide `ConcreteDirectSpec.ofBudgetCount` for `#587`'s even weaker rational hypothesis `budgetLHS ≤ (posteriorChargedAsks s g u).card * floorQ`, and `chargedCount_le_of_prefixReplay` reducing `h_charged_count` to prefix ask/cache agreement!)*
3. `h_visible_mark : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) (hu : S.B.usable i.1), ... → gridTag ... i = some b → η_ev i.1 i.2.1 i.2.2 → signal g (s.terminalCore g u) ∨ ∃ (j : Fin ((Q - 2) - 4)) (k : ReaderCharge.ReaderLeaf.DeskKey), MarkCapacity.route (s.launches u.2.2 (s.cleanCore g u) (ReaderCharge.Suffix.idx j)) = .inr k ∧ ((proj.desk b).bid k.1 k.2).target (u.2.2 (ReaderCharge.Suffix.idx j))`
   *(Notice `hu : S.B.usable i.1` is ALSO provided for free to `h_visible_mark` via `usable_tag_of_spec` / `usableEta`!)*

Inside `remainingReaderHypotheses_of_spec`:
- `fee := LiveFees.installedFee S.B GD` (retaining `installed_budget` untouched!)
- `η := usableEta S.B.usable spec.η_ev`
- `idle`: proved unconditionally from `usable_tag_of_spec S i hnone` + `usableEta_idle` (`0` spec fields used!)
- `hfee`: `hu : S.B.usable i.1` from `S.idle_of_unusable`, then `installed_rowFee_le_chargedCount S ⟨i.1, hu⟩` + `Nat.cast_le.mpr (spec.h_charged_count b₀ b i hu htag)` + `posterior_rateSum_eq_chargedCount proj spec.h_row7_proj b g u` + `ReaderCharge.cast_sum_le`
- `hη`: from `hηi : usableEta S.B.usable spec.η_ev i.1 i.2.1 i.2.2`, extract `hu := hηi.1` and `hη_raw := hηi.2`, then apply `posterior_marked_of_visibleTarget proj spec.h_row7_proj b g u (spec.h_visible_mark b₀ b i hu htag hη_raw)`.

---

## 7. Explicit Open Gaps & Byte-Budget Estimate

### 7.1 Remaining Open Gaps (Named Explicitly)
`ReaderInstalledSuffixBill2752` is a conditional assembly reducer; after discharging the 4 `R.13.3` suffix reductions above, the remaining open concrete supplier gaps to instantiate `ConcreteDirectSpec` (owned by `RL-05` / `RL-06` / `RL-18` / `RL-19` / `RL-32` / `RL-33`) are:
1. **`h_row7_proj` (`R.12.3`–`R.12.5`)**: choosing `proj` with common row-7 active bids whose target sets satisfy `FitsRow 7` (`≤ 2^71 * ⌈2^64 / 135⌉` distinct answers per visible key `(b, es, q)`).
2. **`h_charged_count` (`R.12.1`–`R.12.2` P/W prefix replay)**: showing `installedChargedAsks.card ≤ posteriorChargedAsks.card` (reduced by `chargedCount_le_of_prefixReplay` to ask-query and cache-miss agreement on `0 .. Q - 6` between installed and posterior walks).
3. **`h_visible_mark` (`R.12.5` + `R.13.5.1` release transport)**: joint clause coverage / alarm transport from `η_ev` on usable tagged copies to `signal g C` or a free visible key-word hit `(k, u.2.2 (idx j))` in `proj`'s target set (noting `#597`'s obstruction that padding-only nonsignalling copies have empty free clauses, so `η_ev` on such copies must imply `signal g C`).
4. **Existing non-suffix `ConcreteDirectSpec` inputs**: `h_issued` / `h_direct_agree` / `h_rank_ev` (discharged on winner populations by `winnerDirectSpec`), `upper_basis` / `h_upper_rows` (discharged from `ReleaseOnBase` by `winnerDirectSpecOfRelease`), `famD` / `famM` / `famA` (`R.13.6.2`), `h_machine` (`R.13.5.1`), and `UsE..hpairL` (`R.13.7`).

### 7.2 Size & Elaboration Cost (`GATE.size` / `GATE.memory`)
- **New imports pulled into certificate closure**: **`0` new modules outside `bundle-0101e` closure** (`Uniform2752NonceTightRoute` is already in `bundle-0101e` and `Uniform2752CertificateReader` already imports `Uniform2752NonceSixBill`).
- **Source delta in `src/ReaderInstalledSuffixBill2752.lean`**: **`+150` to `+220` net LoC** (`+6,500` to `+10,000` raw bytes, **`+1,800` to `+3,000` zstd-packed bytes**, **estimated**; net of removing the 4 duplicated field binders across `ConcreteDirectSpec` and `WinnerInputs`).
- **Elaboration cost**: pure algebraic / finite-sum / inductive proofs (`0` `native_decide`, `0` `macro`/`elab`, small `decide +kernel` already compiled in `MarkCapacity.table_bounds`); expected peak RSS `< 2.5 GiB` (**estimated** from existing `ReaderInstalledSuffixBill2752` imports).

---

## 8. Executable Replay Verification Summary (`Carbon3SuffixBillRepair2752.py`)

Verified by `python3 tools/replay_notes.py Carbon3SuffixBillRepair2752`:
1. **`actionTable2752` & `LiveKind` exact rational checks**: all `14/14` rows satisfy `k ≤ 1 ∨ fee = 0` and `0 ≤ fee ≤ floorQ = 1/2^128`; rows `6` and `7` have `fee = floorQ` and `k = 1`; all `8/8` `LiveKind`s satisfy `charge ≤ (actionTable2752 row).fee ≤ floorQ`; exact row-7 mark capacity `2^256 · physicalCap 7 = 2^71 · ⌈2^64 / 135⌉ = 322,638,096,043,556,469,568,787,138,910,193,975,296`.
2. **Exhaustive finite-population check of Theorems 1 & 2 (`usable_tag_of_spec` & `usableEta_idle`)**: `2,592 / 2,592` valid `(fresh', same', tagRow_fresh, obsHead_fresh, hdead, freshRowCount)` instances satisfy `tagRow_fresh e = none ↔ fresh' e = false` and `gridTag i = none ↔ ¬ usable i.1` with `0` counterexamples, while ablations confirm each of `freshRowCount`, `same'`, and `hdead` is individually necessary.
3. **Low-byte frame exclusion & `r6Kind ⊆ A₀` (`#597` §1)**: all `6/6` active `r6Kind` arms (`First`, `Star`, `HitMid`, `DeepEvent`, `HitDQ`, `HitUp` under `actualUpper`) strictly avoid `msg_low = 3` (`{1, 2, 231}`, `{255}`, `{231}`, `{0, 4}`), whereas bare `UpShape` admits low byte `3` (`1` explicit falsifier confirming `#597`).
4. **Suffix execution & visible-mark traces (`#587` & `#597`)**: across `4,096 / 4,096` synthetic suffix traces (including `#597`'s `done`-root zero-padding tree, `sign`-root padded trees, framed reads, cached repeats, `Form` misses, and free uncached asks), `budgetLHS ≤ installedFee ≤ |A₀| · floorQ`, `|A| · floorQ = rateSum`, `Available (fun _ => 7) ↔ route = .inr k`, and prefix ask/cache replay implies `|A₀| ≤ |A|` with `0` failures.
