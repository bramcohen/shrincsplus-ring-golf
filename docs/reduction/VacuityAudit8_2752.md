# Vacuity audit: `physicalReader` and the timed suffix/source-pricing stack at 2,752

Audit against `main` at `69c30347cf1bb73e718c053536faefe18f94763e` of the
concrete reader-service and source-pricing stack on a worker branch at
`5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` and stacked commit
`2edbefe4fc6e66dee5e526d608c05387c688aa21` (together with the three follow-up
policy-guard modules at `33115bb8b8225aa84f832b2a522d2ac0ad6238f8`,
`12645bf3f93c03000b1668a895c1c6dc1f24f6d8`, and
`c8d298caedeb022769077d2b26c8487b7ffd4577`, and the sibling replay-bridge module
at `074c0d3845fa6066663bf0284738048c9f3cf53e`).

Each declaration in the stack is checked for:

1. **Joint satisfiability of hypotheses and soundness** (explicit closed
   satisfying instances, non-degeneracy of all summation and quantification
   domains, and absence of hidden `False`-producing or circular constraints);
2. **Non-triviality of conclusions** (strictly positive charges and inequalities
   on concrete witnesses, not `0 ≤ 0` or division by `0`);
3. **Downstream fit and premise-by-premise discharge inventory** for
   `physicalReader`: for **every** premise of `physicalReader`, which landed or
   in-flight statement discharges it, whether the supplier's conclusion matches
   `physicalReader`'s binder character-for-character (flagging every type or
   adapter gap), whether it is satisfiable on `images2752`, and **which premises
   currently have no active Lean work**.

---

## Summary verdict

| # | Module and declarations | Commit | Verdict |
|---|---|---|---|
| 1a | `src/Uniform2752ReaderPhysical.lean`: `active_exists`, `slots`, `physicalReader` (wrapping `preparedReader` in `src/Uniform2752ReaderAssembly.lean` and `PhysicalTag` in `src/Uniform2752ReaderClock.lean`) | a worker branch, `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` | **PASS** (isolated build verified: `6,941` modules, `0` failed, `8,576 MiB` peak, `0` private-only imports, standard axioms only) |
| 1b | `src/Uniform2752ReaderSuffix.lean`: `Suffix.idx`, `sum_tail`, `state_tail`, `choice_tail`, `state_four`, `ServiceTag.fee_suffix`, `hit_suffix`, `terminal_eq`, `rest_tables` | a worker branch, `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` | **PASS** |
| 1c | `src/Uniform2752ReaderCalm.lean`: `ServiceTag.Calm`, `silent`, `reset`, `tick_suffix`, `clocked_calm`, `PhysicalTag.calm` | a worker branch, `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` | **PASS** |
| 1d | `src/Uniform2752ReaderHistogram.lean` (`cast_sum_le`, `payment_by_tag`, `payment_grid`), `src/Uniform2752ReaderAtoms.lean` (`atom_payment`, `ReaderAtom`, `atomLaw`, `tape_mean`, `ServiceTag.bill`, `bill_mean`), `src/Uniform2752ReaderSource.lean` (`gameAt`, `optionsAt`, `source_counts`) | a worker branch, `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` | **PASS** *(see §3.3 Note B on pairing `source_counts` vs `price_from_counts` with `Bill.charge_bill`)* |
| 1e | `src/Uniform2752ReaderFibre.lean` (`fibre_bill`, `fibre_price`), `src/Uniform2752ReaderKeyPrice.lean` (`key_price`), `src/Uniform2752ReaderBill.lean` (`terminalCore`, `cleanCore`, `marked`, `rateSum`, `charge_bill`) | a worker branch, `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83` | **PASS** |
| 1f | `src/Uniform2752ReaderCounts.lean`: `price_from_counts` (with `src/Uniform2752ReaderPopulation.lean` `addLaunch`, `launch_source` and `src/Uniform2752ReaderPriced.lean` `priced_source`) | a worker branch, `2edbefe4fc6e66dee5e526d608c05387c688aa21` | **PASS** (`rfl` binder fit across `price_from_counts → reindexed_source_price → priced_source → GridBounds.source`) |
| 1g | Supporting policy-guard and replay helpers: `src/Uniform2752ReaderIncidence.lean` (`physicalCap`, `cap_le_hit`, `Bid.guard`), `src/Uniform2752ReaderProposal.lean` (`Proposal`, `proposed`, `act_proposed`), `src/Uniform2752ReaderBalance.lean` (`PrefixBudget`, `balance_eq`, `choice_eq`), `src/Uniform2752ReaderGateReplay.lean` (`PhysicalTag.replay_grid`) | a worker branch, `33115bb8b8225aa84f832b2a522d2ac0ad6238f8`, `12645bf3f93c03000b1668a895c1c6dc1f24f6d8`, `c8d298caedeb022769077d2b26c8487b7ffd4577`, `074c0d3845fa6066663bf0284738048c9f3cf53e` | **PASS** |

Hygiene check across all `30` `src/Uniform2752Reader*.lean` modules on the
audited branch: **zero** banned tokens (`sorry`, `admit`, `axiom`,
`native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, `elab`,
`macro`, `syntax`, `initialize`, `#eval`); `decide +kernel` is used only for
closed rational arithmetic (`1 / 2^160 < 1`, `scalar_top`, `cap_le_hit`).

---

## 1. Joint satisfiability, non-triviality, and module-level soundness

### 1.1 Exact signature of `physicalReader` (`src/Uniform2752ReaderPhysical.lean:57`)

In namespace `Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge`
(with section variables `{I : Type}`, `(a : ShrincsGolf.Adversary images2752.sizes)`,
`(Q : ℕ)`, `(D : Finset ShrincsGolf.Query)`, and `(Ut, Us, Ub, Uo)`):

```lean
def physicalReader {I : Type}
    (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))
    (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : runDomain2752 a ⊆ D)
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x)
    (rows : RowsPremise D Ut Us Ub Uo)
    {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
    (rep : T.Represents (avgKeys nu (Experiment.original D)))
    (hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
        0 < T.mass k → T.live k)
    (panels : T.B → PhysicalTag images2752.sizes I)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (bounds : ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q
      (slots T a Q panels b₀) hu Usable X fee η)
    (transfer : win a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    Reader2752 a Q
```

*(Binder detail: in `src/Uniform2752ReaderPhysical.lean:28`, `variable {K Z I : Type}`
leaves `{I : Type}` as the only surviving outer section variable in
`physicalReader`, because `{Z : Type} [Fintype Z] (T : Tags … Z)` is
re-bound at line `64` and `panels` replaces `P` at line `69`. No `[Fintype I]`
or `[Nonempty I]` is required, so `I := Empty` from
[ReaderService2752 §2](ReaderService2752.md) typechecks directly.)*

### 1.2 Explicit closed satisfying instance for `physicalReader` (with strictly positive suffix fee and amount)

All hypotheses of `physicalReader` are jointly satisfiable on a closed instance
where `T.B`, `Ω`, `Fin (Q - 6)`, `s.rateSum`, `restAt`, `gridMean fee`,
`gridMean X`, and `expectedValue λ r.amount` are all inhabited and strictly
positive:

* Set `I := Empty` and `Q := 380724` (`low : 380724 ≤ 380724`,
  `hi : 380722 ≤ 2^127`; thus `q = Q - 2 = 380722 ≥ 4` and suffix length
  `q - 4 = Q - 6 = 380718 > 0`).
* Let `a₁ : ShrincsGolf.Adversary images2752.sizes` ask a single hash query at
  `padding := (⟨0, 255#512⟩ : ShrincsGolf.Query)` and then return `none`:
  `fun _ => do let _ ← liftM (Alias29.Contest.hQuery padding); pure none`.
  Because `a₁` returns `none` (no forgery submitted), `win a₁ 380724 = 0`.
* Set `D := runDomain2752 a₁` (`domain := Subset.rfl`). By `book_sub`
  (`src/Uniform2752RunDomain.lean:40`), `D` contains all `2^512` one-block
  queries `Bank.book`, hence all `2^256` distinct one-block judge-draw packets
  `OfferClass.packet ℓ leaf parent x` in every block `J` of `layoutDeep D`
  (`top`, `suffix`, `branch`, `leaf`). Consequently `|J| ≥ 2^256` and
  `DrawSplit J` is inhabited on every block.
* Define `Ut, Us, Ub` disabled everywhere (`E := Unit`,
  `enabled := fun _ _ => False`, `e := fun _ _ => ()`, `zeros := fun _ => ∅`,
  so `UpperRow.W = False`) and `Uo` exiting everywhere (`T := Unit`,
  `N := Unit`, `t := fun _ _ => ()`, `nb := fun _ _ => ()`,
  `exitOne := fun _ _ => True`, so `OwnerRow.W = False`). Then `ft, fs, fb, fo`
  hold with `short := fun _ => False` (`pr = 0 ≤ Rates.loss ℓ`,
  `pairs := fun _ _ => Fin.castLEEmb (offers_lt ℓ).le`, `carry := ⟨0, _⟩`, and
  `issue` immediate from `∉ ∅` and `trivial`). Every key `k` has
  `F k := productFail (L2752 D) (W2752 Ut Us Ub Uo) k = ⟨∅, ∅, ∅, ∅⟩`, so every
  `k` is `usable` and `strong`.
* Set `rows := rowsPremise_any D Ut Us Ub Uo` (`src/Uniform2752ReaderRowsTrivial.lean:19`).
* Let `K₀ := RawTable × Experiment.Seed D` (`[Fintype K₀]`, `[DecidableEq K₀]`),
  `Z := K₀`, `p z` the exact rational point mass of
  `λ := avgKeys nu (Experiment.original D)` at `z`, `key := id` (`rep` holds),
  `B := {k : K₀ // 0 < p k}`, `w b := p b.1`, `tagKey b := b.1`, and
  `live k := 0 < p k`. Because `usable (F k)` holds everywhere, `hu` and `full`
  hold, `lostMass F T = 0`, and `∑ b : T.B, T.w b = 1` (`tag_total`), so
  `active_exists` inside `physicalReader` proves `Nonempty T.B`.
* Define `panels : T.B → PhysicalTag images2752.sizes Empty` uniformly by:
  * `v := { t := fun _ _ _ _ _ => ⟨0, by decide⟩, oth := pure false, other := by simp }`
    (`point2752.T = 75723 > 0` in `src/Uniform2752FinalPPoint2752.lean:19`),
    `quiet := rfl`;
  * `panel := { back := 0#256, selector := fun _ => 0#256, grant := fun _ _ e => Empty.elim e.1, payload := fun _ _ _ _ => none, rule := fun _ _ _ => some 0#256 }`;
  * `x := fun e => Empty.elim e.1`;
  * `cls := fun _ _ _ _ => ⟨0, false, fun _ => False⟩`;
  * `coins := fun _ _ => 0`, `pk := 0#128`.
  On `a₁` and `q = 380722 ≥ 1`, `compile (machinePrograms images2752) (underCap a₁ 380722) coins pk`
  is `Raw.ask padding (fun _ => Raw.done false)`. Neither `pad padding 3115008`
  nor `encodedTree` alters `.ask` or `.done`, so `(panels b).tag.pg` is
  `reads padding (Raw.ask padding (fun _ => Raw.done false)) 4` (`5` asks at
  `padding`). In `ReaderService.act` (`src/Uniform2752ReaderService.lean:155–156`),
  `if r = padding then blank 6` is checked **before** `cached`, so launch steps
  `0..3` pay `4 * floorQ` (`Four` and `Calm`) and suffix step `j = 0` (reader
  step `4 < 380722`) also selects `blank 6` (`fee = floorQ > 0`), while suffix
  steps `1..380717` see `.done false` or `none` (`fee = 0`, `mark = False`).
  Thus on every atom `u : ReaderAtom 380722`, `s.rateSum g u = floorQ > 0`,
  `s.bill g u = castQ floorQ > 0`, and for every `b₀, b : T.B`,
  `restAt F T 380724 (slots T a₁ 380724 panels b₀) hu b = castQ floorQ > 0`.
* Set `Ω := T.B` (`[Fintype Ω]`, `[Nonempty Ω]` via `active_exists`),
  `Usable := fun _ => True`, `X := fun _ _ _ => floorQ`,
  `fee := fun _ _ _ => floorQ`, and `η := fun _ _ _ => False`:
  * `bounds.count`: `(0 : ℚ) = 0 * Fintype.card Ω`;
  * `bounds.source`: `castQ floorQ ≤ ∑ b, castQ (T.w b) * castQ floorQ = castQ floorQ`;
  * `bounds.path`: `|Ω| * 2^256 * floorQ ≤ 0 + |Ω| * 2^256 * floorQ + |Ω| * 2^256 * (1 / 2^1500) + |Ω| * 2^256 * (6 * 380718 * floorQ^2)`;
  * `transfer`: `win a₁ 380724 = 0 ≤ FAILURE + castQ biasFactor * castQ floorQ`.
* **Non-triviality of `r := physicalReader … : Reader2752 a₁ 380724`:**
  `expectedValue λ r.amount = castQ (5 * floorQ) > 0`, with `r.cmp` bounding
  strictly positive `5 * floorQ` against `Strong2754P.quote` at every permitted
  `(L, w)` and `r.top` proving `win a₁ 380724 ≤ castQ biasFactor * castQ (5 * floorQ)`.

### 1.3 Module-by-module audit of `Calm`, `Suffix`, `Histogram`, `Atoms`, `Source`, `Fibre`, `KeyPrice`, `Bill`, and `Counts`

1. **`active_exists` and `slots` (`Uniform2752ReaderPhysical.lean:32–49`):**
   * `active_exists` avoids adding `[Nonempty T.B]` to `physicalReader`: from
     `law_of_facts Ut Us Ub Uo ft fs fb fo`, `lost_small` gives
     `lostMass F T ≤ 1 / 2^160 < 1`, and `tag_total` gives
     `∑ b : T.B, T.w b = 1 - lostMass F T > 0`, which is impossible if `T.B` is
     empty. `slots T a Q panels b₀` reuses `(panels b₀).v` and
     `(panels b₀).quiet` at `none` (with `service := none`, so `idle` holds by
     `rfl`) and attaches `(panels b).slot (machinePrograms images2752) a (Q - 2)`
     at `some b` (discharging `paid` via `(panels b).paid`).
   * **Note on `∀ b₀` in `bounds`:** In `GridBounds F T Q (slots T a Q panels b₀) hu Usable X fee η`,
     `count` and `path` do not mention `slots`, and `source` evaluates
     `restAt F T Q (slots T a Q panels b₀) hu b`, which inspects `slots`
     **exclusively at `some b`**. Hence `GridBounds … (slots T a Q panels b₀) …`
     is definitionally (`rfl`) independent of `b₀ : T.B`. Quantifying `∀ b₀`
     cleanly avoids leaking `Classical.choice (active_exists …)` into the
     premise type.
2. **`Suffix` (`Uniform2752ReaderSuffix.lean`) and `Calm` (`Uniform2752ReaderCalm.lean`):**
   * **No `Nat`-subtraction degeneracy:** At `q = Q - 2` with `low : 380724 ≤ Q`,
     `q ≥ 380722 ≥ 4`, so `Suffix.idx : Fin (q - 4) → Fin q` (`i ↦ 4 + i.val`)
     bijects `Fin (Q - 6)` onto `{i : Fin (Q - 2) | ¬ i.val < 4}`. (Moreover,
     `sum_tail` holds for **every** `q : ℕ`, since both domains are empty when
     `q ≤ 4`.)
   * **Exact memory and tick-balance reset at step `4` (`Calm.reset`, `Calm.tick_suffix`):**
     For `s = (panels b).tag pg a q`, steps `0, 1, 2, 3` execute the `4`
     prepended `reads padding … 4` asks. Because `padding_unframed : frame padding = none`
     (`Uniform2752ReaderTicket.lean:19`), `ReaderService.act` takes the
     `r = padding` branch (`blank 6`), where `(actionTable2752 6).k = 1`,
     `mark = False`, and `next = ()`. Starting from `((), 0)`, each of the four
     steps updates the saved tick balance to `0 + 1 - 1 = 0` (`state_four`), so
     at step `4` the policy enters the `q - 4` suffix with initial memory `()`
     and **zero** carried tick credit (`choice_tail`), and emits **no** mark on
     steps `0..3` (`hit_suffix`).
   * **Core cleaning in `terminal_eq` (`Uniform2752ReaderSuffix.lean:126`):**
     `terminalPay` evaluates `signal g c` on the raw terminal core `c` of `erun`
     and `s.suffixHit d {c with otherBad := false}` / `s.suffixFee d {c with otherBad := false}`
     on the cleaned core, matching `readout` (`Uniform2754TransportBottomDriverVisible.lean`)
     by `rfl` after `fee_suffix` and `hit_suffix`.
   * **Measure swap in `rest_tables` (`Uniform2752ReaderSuffix.lean:136`):**
     Swaps `avg (fair q)` inside the two finite `tab` expectations (`r : Starts`,
     `H : DigTab`) via `avg_ev`, preserving the full fair tape `e : Tape q`
     (including its `4` launch cells) so `Atoms.bill_mean` equates
     `expectedValue (atomLaw q g dd) (s.bill g) = s.rest g dd`.
3. **`Histogram`, `Atoms`, `Source`, `Fibre`, `KeyPrice`, `Bill`, and `Counts` (`2edbefe4fc6e66dee5e526d608c05387c688aa21`):**
   * **Two valid paths to `GridBounds.source`:**
     1. *Global tag-level path (`Source.source_counts`):* Sums over `PairGrid Ω`
        grouped directly by `tag : PairGrid Ω → Option T.B` and
        `obs : PairGrid Ω → ReaderAtom (Q - 2)`, outputting
        `castQ (gridMean pay) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b`
        (`rfl`-equal to `GridBounds.source` at `pay := fee + ind η`).
     2. *Per-key fibre path (`Counts.price_from_counts` → `reindexed_source_price` → `Priced.priced_source`):*
        `Counts.price_from_counts` bounds the per-key fibre sum of
        `castQ (addLaunch Us (fee + ind η) …)` by `ids.card * T.amount … k`
        using `KeyPrice.key_price`, `Fibre.fibre_price`, `Fibre.fibre_bill`, and
        `Bill.charge_bill`. Feeding that per-key bound into
        `Machine.reindexed_source_price` (`5f980e3df89d99d5c3988f69ccd086e3d4616ab1`)
        and cancelling the finite `ENNReal` constants `castQ (lostMass F T)` and
        `castQ (credit (lostMass F T))` via `Priced.priced_source` (`cancel_const`,
        using `ENNReal.ofReal_ne_top`) yields `GridBounds.source` with **zero**
        finiteness hypothesis on `restAt` or `T.amount`.
   * **Non-trivial heterogeneous witness for `Counts.price_from_counts` (`2edbefe4fc6e66dee5e526d608c05387c688aa21`):**
     Take `(a₁, Q = 380724, D)` and `(panels b)` as in §1.2, let
     `Ω := Fin (2^204) × ReaderAtom 380722` (`[Fintype Ω]`, `[Nonempty Ω]`),
     `Us ω := ω.1.val ≠ 0` (`|{¬Us}| / |Ω| = 1 / 2^204 ∈ (0, 1 / 2^160]`), and
     take a two-point key space `K := Bool` with `F false := ⟨∅, ∅, ∅, Finset.univ⟩`
     (`¬ usable (F false)`, mass `1 / 2^204`) and `F true := ⟨∅, ∅, ∅, ∅⟩`
     (`usable (F true)`, mass `1 - 1 / 2^204`, single live tag `b⋆` with
     `(T.xi true).wt (some b⋆) = 1`), `key (ω, _, _) := decide (ω.1.val ≠ 0)`
     (`factor` holds), `tag i := if Us i.1 then some b⋆ else none` (`present`
     holds), and `obs (ω, _, _) := ω.2`. If `atomLaw 380722 (gameAt … b⋆) (optionsAt … b⋆)`
     is uniform on `ReaderAtom 380722` (or replicated by rational weights into
     `Ω`), `count` holds with equality; setting `fee ω _ _ := if Us ω then floorQ else 0`
     and `η ω _ _ := False` satisfies `off`, `flag`, and `cost`
     (`floorQ ≤ floorQ = s.rateSum g u`), and `price_from_counts` yields
     strictly positive bounds on both fibres:
     `ids.card * 1` at `k = false` (charging `addLaunch = 1` on unusable copies)
     and `ids.card * castQ (5 * floorQ)` at `k = true` (charging
     `addLaunch = 4 * floorQ + floorQ` on usable copies).

---

## 2. Downstream fit into `images2752_security`

* `physicalReader` returns
  `Short2755.Primary.RootGame.Alias29.External.Strong2754P.Reader2752 a Q`,
  matching the exact target type of `R a Q low hi` in:
  * `Alias29.U2752.images2752_security` (`src/SecurityClose2752.lean:67–70` on `main`),
  * `Narrow.security_images2752_rankStep` (`src/Uniform2752FinalPProductRootCostV5N.lean:160` on `main`), and
  * `Strong2754P.security_images2752` (`src/Uniform2752SecurityImages2752.lean:105–107` on `main`).
* Compared to `preparedReader` (`src/Uniform2752ReaderAssembly.lean:41`, audited
  in [VacuityAudit4_2752](VacuityAudit4_2752.md) §2), `physicalReader`
  eliminates the three abstract slot binders `(z : Option T.B → Slot (Q - 2))`,
  `(idle : (z none).service = none)`, and
  `(paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)` by constructing
  `slots T a Q panels b₀` from concrete `panels : T.B → PhysicalTag images2752.sizes I`,
  proving `Nonempty T.B` internally via `active_exists`, discharging `idle` by
  `rfl`, and discharging `paid` via `(panels b).paid`.
* Internally, `preparedReader` feeds the **exact same** `amount` definition
  `T.amount (fun k => usable (F k)) (tagValue F T Q (slots …) hu)` into both
  `Reader2752.cmp` (via `prepared_comparison`) and `Reader2752.top` (via
  `grid_top` and `scalar_top : floorQ + biasFactor * debit (Q - 6) ε ≤ biasFactor * credit ε`),
  closing rows **R11** and **R** of [LeanRemaining2752](LeanRemaining2752.md)
  with no remaining obligations.

---

## 3. Premise-by-premise discharge inventory for `physicalReader`

### 3.1 Master premise table

| # | `physicalReader` premise(s) | Discharging statement (branch & commit SHA) | Exact binder match? | Satisfiable on `images2752`? | Active owner / status |
|---|---|---|---|---|---|
| 1 | `a`, `Q`, `low : 380724 ≤ Q`, `hi : Q - 2 ≤ 2^127` | Supplied by caller `Alias29.U2752.images2752_security` (`src/SecurityClose2752.lean:67–69` on `main`, `69c30347cf1bb73e718c053536faefe18f94763e`). *(Companion keygen floor `hkg` **G** is also landed on `main`: `KeygenFloor.hkg` in `src/Uniform2752KeygenPrefix.lean:619`.)* | **YES (`rfl`)** | **YES** (for all admissible `(a, Q)`) | **DONE on `main`** |
| 2 | `D : Finset Query`, `domain : runDomain2752 a ⊆ D` | `Uniform2752.Machine.exists_issue_domain` (`src/ReaderIssueDomain2752.lean:20`, **landed on `main`** at `c990b1463` / `69c30347cf1bb73e718c053536faefe18f94763e`), taking `extra := runDomain2752 a ∪ D_extra` (`extra ⊆ D` is projection `.1`). | **YES** (`extra := runDomain2752 a` gives `runDomain2752 a ⊆ D` directly; `(subset_union_left).trans h_extra` when `extra` is larger) | **YES** (Note: `Bank.book ⊆ runDomain2752 a` already contains all one-block queries, including `request σ addr` and all tag-3 framed message queries `Projection.msg r m` since `(msg r m).1 = 0` in `src/Alias29MessageWords.lean:20`; `exists_issue_domain` adds `footprint (lost sk)` and `footprint (lossAndSign images2752 lost sk m)`) | **Landed on `main`** (concrete `lost` / `extra` argument plugged in at top assembly) |
| 3 | `Ut`, `Us`, `Ub` (`RawTable → SecretKey → UpperRow …`) and `Uo` (`RawTable → SecretKey → OwnerRow (layoutDeep D)`) (**R1**) | Structural wrapper `Reader.Rows.Ut`, `Rows.Us`, `Rows.Ub`, `Rows.Uo` from `RowData D` (`src/Uniform2752ReaderRows.lean:85–92` on a worker branch, `2740c8cf1a718e8c2e6ed3a73729cbc235d8fbb8`), plus `Reader.Machine.ZeroReturn` (`src/Uniform2752ReaderMachine.lean:64`) and `PlaceLayers.allSched` (`src/Uniform2752ReaderPlaceLayers.lean:261`). | **ADAPTER + OPEN CORE** — `Rows.Ut R` has type `UpperRow …` (wrap as `fun _ _ => Rows.Ut R` or `fun ρ sk => Rows.Ut (R ρ sk)` to match `RawTable → SecretKey → …`), **and `RowData D` itself has no concrete instance yet**. | **YES** ([ReaderAssembly2752 §2](ReaderAssembly2752.md): normalized endpoint extraction at fixed distinguished chain coordinates `d0`, completed `ZeroReturn` union for `zTop/zSuf/zBr`, and isolated zero-base owner exit `exitOne` of Rebase §4) | **PARTIAL / UNWORKED CORE** — structural shell on `2740c8cf1a`, **nobody currently writing the concrete `RowData D` instance** |
| 4 | `ft`, `fs`, `fb` (`∀ ρ sk a x, UpperFacts (U ρ sk) a x ℓ` at `ℓ = 3, 2, 1`) and `fo` (`∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x`) (**R2, R3**) | Target types `UpperFacts` and `OwnerFacts` defined in `src/Uniform2752MaskFirstFacts.lean:44, 71` on `main`. *(No supplier on `main` or any branch; `SignDirectSeries2752` / `SignDirectOffers2752` on a worker branch at `75d96d029099a00db6dc2f97964f6642b33ec19e` / `21ab18caf24b` targets honest-signing `GiveUp.DirectRows.Fields` on `DirectDomain.domain`, **not** `UpperFacts`/`OwnerFacts` on `layoutDeep D`.)* | **NO SUPPLIER YET** (target types on `main` match `physicalReader`'s binders verbatim) | **YES** ([ReaderFirstPass2752 §§2–6](ReaderFirstPass2752.md): `Bank.book ⊆ D` supplies `DrawSplit` on every `layoutDeep D` block; deterministic square-cursor list on non-draw prefix bounds `short` by `Rates.loss ℓ`; local tree/menu/judge simulation forces return `1` off `short` and `exhausted`, excluding `zeros` and proving isolated `exitOne`) | **FLAG: NOBODY WORKING ON THIS** (**R2** and **R3** on `layoutDeep D`) |
| 5 | `rows : RowsPremise D Ut Us Ub Uo` (**R5**) | `Strong2754P.rowsPremise_any D Ut Us Ub Uo` (`src/Uniform2752ReaderRowsTrivial.lean:19` on a worker branch, `2740c8cf1a718e8c2e6ed3a73729cbc235d8fbb8`). | **YES (`rfl`)** — polymorphic over arbitrary `(D, Ut, Us, Ub, Uo)`. | **YES** (unconditionally inhabited; `Reader2752.rows` is not read downstream by `security_images2752`) | **DONE on branch** (`2740c8cf1a`, awaiting merge to `main`) |
| 6 | `{Z : Type} [Fintype Z]`, `T : Tags (RawTable × Experiment.Seed D) Z`, `rep`, `hu`, `full` (**R4**) | Target structure `Tags` on `main` (`src/Uniform2752ReaderPreparation.lean:77`). Partial leaf wrapper `Replica.leaves` and `Replica.represents` on a worker branch (`src/ReaderReplicaLeaves2752.lean:21–28`, `5f980e3df89d99d5c3988f69ccd086e3d4616ab1`); 4-layer WOTS chain schedule `PlaceLayers.allSched` on `2740c8cf1a718e8c2e6ed3a73729cbc235d8fbb8`. | **PARTIAL (`Leaves` only, not `Tags`)** — `Replica.represents` discharges `Leaves.Represents`, **not** the `Tags` fields (`B, w, tagKey, live, live_pos, tag_live, tag_mass`) or `hu`, `full`. | **YES** ([ReaderPreparation2752 §§1–2](ReaderPreparation2752.md), [ReaderMixture2752 §2](ReaderMixture2752.md): finite rational preparation tree `Z` + `SF (decoderP point2752 v_z (F k))` selector weights `w(z, i) = p(z) s_z(i)` on usable positive-mass leaves) | **FLAG: NOBODY WORKING ON CONCRETE `Tags` INSTANCE (`prepare2752`)** |
| 7 | `{I : Type}`, `panels : T.B → PhysicalTag images2752.sizes I` (**R6**) | `PhysicalTag` (`src/Uniform2752ReaderClock.lean:27` on `5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83`), plus `Bid.guard` (`33115bb8b8225aa84f832b2a522d2ac0ad6238f8`), `Proposal` / `act_proposed` (`12645bf3f93c03000b1668a895c1c6dc1f24f6d8`), and `PrefixBudget` / `choice_eq` (`c8d298caedeb022769077d2b26c8487b7ffd4577`). | **FRAMEWORK ONLY** — `PhysicalTag` matches `physicalReader` by `rfl`, **but no concrete `panels` function for `images2752` is written yet** *(see §3.3 Note C for two `enlarged sz` / `Seed.Form` requirements on `cls`)*. | **YES** (`I := Empty`, physical `Scan` carry from tag `b`, 4-family `Panel` matching `schema (Δω ω)`, packet `Proposal` with row-6 seed forms and cardinality-guarded physical marks, prepared `coins` and `pk`) | **FLAG: NOBODY WRITING CONCRETE `panels` INSTANCE** (generic `PhysicalTag` + guard framework is done) |
| 8a | `{Ω : Type} [Fintype Ω] [Nonempty Ω]`, `Usable`, `X`, `fee`, `η`, and `bounds.count : \|{¬Usable}\| = lostMass F T * \|Ω\|` (**R8 / R10**) | `Machine.reader_unusable_mass` (`src/ReaderUsable2752.lean:36` on a worker branch, `5f980e3df89d99d5c3988f69ccd086e3d4616ab1`). | **MISMATCH (existential `ε` vs `lostMass F T`)** — `reader_unusable_mass` proves `∃ ε : ℚ, 0 ≤ ε ∧ ε ≤ 1/2^160 ∧ \|{¬Us}\| = ε * \|Ω\|`, whereas `bounds.count` requires `ε = lostMass F T` *(see §3.2 Mismatch 1)*. | **YES** (under `rep` and `factor : ∀ z, usable (F (r_src.out (e_src z))) ↔ Usable z.1`, both `\|{¬Usable}\| / \|Ω\|` and `lostMass F T` equal `Pr[¬usable \| avgKeys nu (original D)]`) | **FLAG: BRIDGE + CONCRETE `(Ω, e_src, factor)` UNWORKED** |
| 8b | `bounds.source : castQ (gridMean (fee + ind η)) ≤ ∑ b, castQ (T.w b) * restAt … b` (**R6 / R8 / R10**) | Chain: `Counts.price_from_counts` (`2edbefe4fc6e66dee5e526d608c05387c688aa21`) → `Machine.reindexed_source_price` (`5f980e3df89d99d5c3988f69ccd086e3d4616ab1`) → `Priced.priced_source` (`5bcf3a4c4165ba0826aaf4a6fc25dfeb360c0b83`). *(Alternative direct path: `Source.source_counts` on `5bcf3a4c41`.)* | **YES (`rfl`) across the 3-theorem chain!** Leaves concrete physical inputs `factor`, `off`, `present`, `flag` (`η → s.marked`), `cost` (`fee ≤ s.rateSum`), and per-key atom `count`. | **YES** ([ReaderPreparation2752 §4](ReaderPreparation2752.md), [ReaderService2752 §§4–5](ReaderService2752.md): `raw_ev` selector-option law + suffix replay `PhysicalTag.replay_grid` + `Bid.guard` + `Balance.choice_eq`) | **REDUCTION DONE; PHYSICAL `flag`, `cost`, `count` UNWORKED** |
| 8c | `bounds.path` (player-path sum bound on `Ω × Fin (2^128) × Fin (2^128)` at `Q - 6` and `lostMass F T`) (**R7, R9, R10, F**) | `Seed.installedPath2752_gates` (`src/ReaderGrid2752.lean:138` **on `main`**). Supporting reductions on a worker branch (`e85d64791ce3083b6b26241d7ef71b71b9b7aed6`): `ReaderPlace2752.coupledFour2752_place`, `ReaderSignal2752.signal_of_parts`, `ReaderMiddleGate2752.physMid_hit`. | **CONCLUSION `rfl` MATCH; `G` BINDER MISMATCH (`ReaderGateOff` vs `ReaderGateP`)** — at `Ω₀ := Ω`, `Us := Usable`, `N := Q - 6`, `T := fee`, `ε := lostMass F T`, conclusion matches `bounds.path` by `rfl` (`launchDelta`), **but** `installedPath2752_gates` takes `ReaderGateOff` rather than `ReaderGateP` *(§3.2 Mismatch 2)*, and its R7/R9/R10/F physical sub-premises remain open. | **YES** ([ReaderPath2752 §§2–4](ReaderPath2752.md), [ReaderGuards2752 §§2–4](ReaderGuards2752.md)) | **FLAG: MULTIPLE SUB-PREMISES UNWORKED (`F = 3217187`, R7 `Δω/G`, R9 `lastWriter/StepsOff/issueLog/hIb/hKb/hLb`, R10 `eD/eM/eA/budget`)** |
| 9 | `transfer : win a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X)` (**R8, K/A, S/A**) | **Route A (preferred):** `Machine.installedWin_permuted` (`src/ReaderPermuted2752.lean:45` on a worker branch, `5f980e3df89d99d5c3988f69ccd086e3d4616ab1`), with `Replica.pad` + `Replica.reindex` and `readerExchange_injective`. *(Sub-inputs in flight: `KeygenTie.tie` / `total_2752` on `7aa41f3b584f2408db0716623638194a3fdedbeb`, scan-node/swap `lost_bound` setup on `886b67d4cb` / `1438bb73cb` / `22df4de628`, and `DirectOutput.joint` for `tail ≤ 1/2^395` on `75d96d029099a00db6dc2f97964f6642b33ec19e`.)*<br>**Route B (legacy):** `Retained.retained_win` (`src/Uniform2752ReaderRetained.lean:102` on `main`). | **Route A: YES (`rfl`)** at `s := images2752`, `adv := a`, `r' : Replica (readerBaseDraw images2752 a D)` with `r'.I = Ω` and `X := readerIndicator …` (and drops `images2752.Completeness`!).<br>**Route B: NO** — outputs `ofReal floorQ` (`failure_floor.symm`) times `installed …`, needing `images2752.Completeness` + an unbuilt `installed ≤ castQ (gridMean X)` lemma. | **YES** (`key ≤ 717 / 2^142`, `tail ≤ 1 / 2^395`, `717/2^142 + 2^256/2^395 ≤ FAILURE` already proved by `reader_issue_budget`, and adaptive 4-family exchange is fibrewise bijective) | **ACTIVE (`key` & `tail` in flight); destination injection `e_dst` on physical `Ω` still open** |

---

### 3.2 Exact type/binder mismatches and adapter gaps to fix before assembly

1. **Mismatch 1 — `GridBounds.count` (`lostMass F T`) vs `Machine.reader_unusable_mass` (`∃ ε`):**
   * `physicalReader` (`Uniform2752ReaderGrid.lean:35`) requires:
     `(Fintype.card {ω // ¬ Usable ω} : ℚ) = lostMass F T * Fintype.card Ω`.
   * `Machine.reader_unusable_mass` (`src/ReaderUsable2752.lean:36` on
     `5f980e3df89d99d5c3988f69ccd086e3d4616ab1`) returns an existential
     `∃ ε : ℚ, 0 ≤ ε ∧ ε ≤ 1 / 2^160 ∧ (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω`,
     discarding its internal identity
     `prob : Pr[fun k => ¬ usable (bad k) | p] = ENNReal.ofReal (ε : ℝ)`
     (line `51`). Likewise, `lost_small` (`src/Uniform2752ReaderTags.lean:42`)
     proves `Pr[fun k => ¬ usable (F k) | keys] = castQ (lostMass F T)` only as
     a private `have`.
   * **Fix (~10 lines):** Export `prob_not_usable_eq_lostMass` from
     `Uniform2752ReaderTags` (or strengthen `reader_unusable_mass` to take
     `rep : T.Represents p` and output `ε = lostMass bad T` directly via
     injectivity of `ENNReal.ofReal` on nonnegative rationals).

2. **Mismatch 2 — `ReaderGateOff` in `installedPath2752_gates` (`main`) and `PhysicalTag.replay_grid` (`074c0d3845`) vs `ReaderGateP` in `ReaderPlace2752` (`e85d64791c`):**
   * At `Ω₀ := Ω`, `Us := Usable`, `N := Q - 6`, `pg := machinePrograms images2752`,
     `T := fee`, and `ε := lostMass F T`, the conclusion of
     `Seed.installedPath2752_gates` (`src/ReaderGrid2752.lean:204` on `main`) is
     **definitionally (`rfl`) identical** to `GridBounds.path` (unfolding
     `launchDelta`).
   * However, `installedPath2752_gates` (and `PhysicalTag.replay_grid` in
     `src/Uniform2752ReaderGateReplay.lean:34`) takes
     `G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V`,
     whereas `src/ReaderPlace2752.lean` (`e85d64791ce3083b6b26241d7ef71b71b9b7aed6`)
     defines a separate structure `ReaderGateP sz K V`.
   * **Fix (~10 lines):** Either add `coupled_grid_place` /
     `installedPath2752_place` calling `coupledFour2752_place`, or provide a
     conversion `ReaderGateP → ReaderGateOff` under pairwise disjointness of the
     four family decoders in `fams4` (`T₀ := G.T`, `Inst := Gen G.sk`,
     `hN := fun _ _ => rfl`, [VacuityAudit4_2752 §1.1](VacuityAudit4_2752.md)).

3. **Mismatch 3 / Seam Requirements — `PhysicalTag` (`enlarged sz`) vs `gridService` (`sz`) and `Seed.First` (`J`):**
   * **History stripping and seed-form row `6` in `PhysicalTag.cls`:**
     `PhysicalTag.cls` (`Uniform2752ReaderClock.lean:32`) has type
     `Classifier (enlarged images2752.sizes) I` (or `fun _ => c` for
     `c : Proposal (enlarged images2752.sizes) I` via `Uniform2752ReaderProposal.lean`).
     At suffix step `j : Fin (Q - 6)`, `PhysicalTag.at_suffix` shows that `s.tick`
     inspects `observe (session o back w.1, w.2)`, whose history is
     `w.1.2.map (record o) ++ pref back (enlarged sz)` (4 trailing `.read padding back`
     entries). For unframed `r ≠ padding`, `Ticket.cached_record` ensures
     `(cached r (history o back es)).isSome = (cached r es).isSome`, so cache
     decisions match `Run (gridService Δω dω ω)`; however:
     1. `cls` must apply `Panel.strip` (`es.take (es.length - 4)`) before reading
        any history-dependent release or upper-group state, just as `Panel` does;
     2. Because `ReaderService.policy` does **not** wrap `Seed.seed`
        (`src/Uniform2752PlayerPathPolicy.lean:101`), `cls` must explicitly
        return `silentBid 6` (`row = 6`, `active = true`, `fee = floorQ`) on
        every uncached `Seed.Form r` (`Salt r ∨ Coef r ∨ Bottom r`) so that
        `s.rateSum` pays the `floorQ * Jx ω` term required by `budget` in
        `installedPath2752_gates`.
   * **Matching `Panel.schemaAt` to `schema (Δω ω)` (`PhysicalTag.replay_grid`'s `same` premise):**
     `Panel.schemaAt H o` answers `some (panel.selector (l, H l))` when
     `frame r = some l` (low byte `3`) and `some panel.back` when `r = padding`
     (low byte `255`). Because neither low byte `3` nor low byte `255` can be a
     deep cell (low byte `231`), a `Seed.Form` (low bytes `1, 2, 231`), or a
     decoded `fams4` cell (`RecShape` and `UpShape`), `schema (Δω ω)` falls
     through to `some ((Δω ω).bg r)` on both classes. Setting
     `(Δω ω).bg padding := panel.back` and
     `(Δω ω).bg r := panel.selector (l, H l)` on `frame r = some l` makes
     `((panels b).panel.schemaAt H o).service (Panel.suffix e) = gridService Δω dω ω`
     hold on every supported copy.

4. **Note on `Source.source_counts` vs `Counts.price_from_counts` + `Bill.charge_bill`:**
   * `Bill.charge_bill` (`Uniform2752ReaderBill.lean:40`) proves
     `castQ (4 * floorQ + (t + ind η)) ≤ castQ (4 * floorQ) + s.bill g u` with
     `4 * floorQ` added on both sides, matching `Counts.price_from_counts`
     (`2edbefe4fc6e66dee5e526d608c05387c688aa21`) → `reindexed_source_price` →
     `Priced.priced_source` with **exact (`rfl`)** binder types.
   * If a caller instead uses `Source.source_counts` (`Uniform2752ReaderSource.lean:31`)
     directly without `addLaunch`, `source_counts`'s `active` binder asks for
     the launch-free inequality `castQ (pay i.1 i.2.1 i.2.2) ≤ s.bill g (obs i)`
     (obtainable from `charge_bill` via `Priced.cancel_const` or its inner
     2-line proof).

---

## 4. Flagged premises and sub-premises with no active Lean work

Surveying `main` (`69c30347cf1bb73e718c053536faefe18f94763e`) and all in-flight
worker branches identifies **six concrete obligations** needed to instantiate
`physicalReader` on `images2752` that **nobody is currently working on in Lean**:

1. **Concrete `RowData D` machine instantiation for `Ut, Us, Ub, Uo` (R1 core):**
   `Uniform2752ReaderRows.lean` (`2740c8cf1a718e8c2e6ed3a73729cbc235d8fbb8`)
   proves `enabled_hi`, `e_hi`, `t_hi`, `nb_F` from an abstract `R : RowData D`,
   and `Uniform2752ReaderMachine.lean` defines `ZeroReturn`, **but no branch is
   writing the concrete `RowData D` record** (extracting normalized upper/owner
   inputs `eTop, eSuf, eBr, carry0` from distinguished source coordinates on
   `layoutDeep D`, connecting `PlaceLayers` to the machine's leaf build for
   `zTop, zSuf, zBr`, and defining the isolated zero-base owner exit relation
   `exitOne` of Rebase §4).
2. **All-argument first-pass facts `ft, fs, fb, fo` on `layoutDeep D` (`UpperFacts` at `ℓ = 3, 2, 1` and `OwnerFacts`, rows R2 and R3):**
   **No branch is constructing `UpperFacts` or `OwnerFacts`
   (`src/Uniform2752MaskFirstFacts.lean`).** The in-flight honest-signing retry
   work (`SignDirectSeries2752`, `SignDirectOffers2752`, `SignDirectRows2752` on
   `75d96d029099a00db6dc2f97964f6642b33ec19e`) proves `FirstPass` only along
   reached `ReadyStrong` signing prefixes on `DirectDomain.domain` for
   deliverable **A/S**; it does not build the all-argument `(ρ, sk, a, x)`
   non-draw square-cursor list on `layoutDeep D` (**R2**) or the local
   tree/menu/judge simulation excluding all `zeros` witnesses and proving finite
   isolated `exitOne` on unvisited owner blocks (**R3**,
   [ReaderFirstPass2752](ReaderFirstPass2752.md)).
3. **Physical `Tags` instance (`T, rep, hu, full`, row R4) and `H²`-completed replicated exterior `(Ω, Usable, e_src, e_dst, factor, count)` (rows R4 / R8):**
   In-flight work covers only WOTS chain swaps (`PlaceLayers` on `2740c8cf1a`)
   and the generic `Replica → Leaves` wrapper (`ReaderReplicaLeaves2752` on
   `5f980e3df8`). **Nobody is building the multi-block physical preparation
   kernel** ([ReaderMixture2752 §2](ReaderMixture2752.md),
   [ReaderPreparation2752 §§1–4](ReaderPreparation2752.md),
   [ReaderGuards2752 §2](ReaderGuards2752.md): upper cylinder completions, deep
   `(r/B)·(1/r)` representative lifts, owner status/record rebase, `SF` selector
   expansion into `Tags`, `raw_ev` selector-option cancellation, the `H²`
   completion-product exterior `Ω`, source equivalence `e_src` with `factor` and
   per-key atom `count`, destination exchange injection `e_dst`, and the 10-line
   `ε = lostMass F T` bridge of §3.2 Mismatch 1).
4. **Concrete `panels : T.B → PhysicalTag images2752.sizes I` and physical four-family gate `(Δω, G)` (rows R6 / R7 concrete instantiation):**
   The `PhysicalTag` / `Panel` / `Incidence` / `Proposal` / `Balance` framework
   (`5bcf3a4c41`..`c8d298caed`) and `ReaderPlace2752` (`e85d64791c`) are generic.
   **Nobody is instantiating the concrete 2,752 `Panel`, `Proposal` classifier,
   and `(Δω, Q, M, R, U)` four-family records** (`AllSites`, `VarSel`,
   `FixedIn`, `ValOut`, `UniqueM`, `PhysLive`, `RecShape`, `UpShape`, target
   cardinality bounds `≤ 2^256 * physicalCap row` for `Bid.guard`,
   `PrefixBudget` for linked terminals, and `flag` / `cost` linking R10's
   `(η, fee)` to `(s.marked, s.rateSum)`).
5. **Successful sign call floor `3217187` (row F) and R9 sign / verification / residual witnesses in `GridBounds.path` (`installedPath2752_gates`):**
   * **Row F (`SignCallFloor2752.lean`, `3217187 ≤ calls h (machinePrograms images2752 .sign (sk, m))`):**
     Paper port note [Uniform2754WorkerThreeSignCallFloor2752](Uniform2754WorkerThreeSignCallFloor2752.md)
     is on `main`, **but zero Lean exists on `main` or any branch** (needed for
     `fits` in `installedPath2752_gates` so `B = 3,115,008` inserted padding
     asks fit inside `N = Q - 6`).
   * **R9 physical witnesses (`lastWriter`, `so : StepsOff …`, `bytes` & `issueLog` for `signal_of_parts`, and per-exterior residual bounds `hIb, hKb, hLb`):**
     **Nobody is currently proving these R9 arguments in Lean.**
6. **R10 live-fee expectation inequalities and snapshot budget (`hD0, hM, hA, hJ, eD, eM, eA, budget` in `installedPath2752_gates`):**
   **Nobody is currently proving the three conditional fibre-variation bounds**
   `eD : ∑ D0 ≤ ∑ H0`, `eM : ∑ M ≤ readerGamma * ∑ Z`, `eA : ∑ A ≤ ∑ Hu`
   ([ReaderPath2752 §3](ReaderPath2752.md)) or the pointwise policy-rate
   inequality `budget : floorQ * Jx ω + H0 + readerGamma' * Z + Hu + floorQ * star ≤ fee`
   in Lean.
