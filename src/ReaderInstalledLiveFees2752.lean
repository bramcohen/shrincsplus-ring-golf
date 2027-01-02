import ReaderInstalledWalkGates2752
import ReaderLiveFees2752
import ReaderResidual2752

/-! # Concrete 8-kind R6 classifier, budget, and `fibre_hits`/`union_hits` family bounds
(`R.13.5.2`, `R.13.6.1–2`)

Checklist leaf: **`R.13.5.2`** (`ReaderInstalledLiveFees2752.r6_classifier_and_fibre_hits`,
census `4.4.1–6`):
* **Audit D6 (concrete R6 classifier)**: defines concrete `r6Kind` and `r6Row` on the actual
  serviced walk `(GD, B, ω)` and proves unconditionally (0 open premises):
  - `r6_kind_row` (every classified step takes `k.row`),
  - `r6_hJ` (`(J (states ...) : ℚ) ≤ liveJ (r6Kind B GD ω) (Q - 6)` with equality),
  - `r6_star_le` (`drawStars B ω.1 a' s' ≤ liveStar (r6Kind B GD ω) (Q - 6)` via `not_form_starQuery`),
  - `installed_budget` via `ReaderLiveFees2752.budget_of_kinds`,
  - `installed_hD0`, `installed_hM` (via `ind_hitMid_le_middleCount`), `installed_hA`, `installed_d0..j0`.
* **Audit D5 (`fibre_hits` and `union_hits` / `eD_of`)**: proves `eD_of_fibre_hits`,
  `eM_of_fibre_hits`, and `eA_of_fibre_hits` directly by applying `ReaderLiveFees2752.fibre_hits`
  and `ReaderLiveFees2752.eD_of` / `union_hits3` on the per-location partitions `e l : (Ω × Half × Half) ≃ C l × V l`
  (partition/count witnesses owned by `R.13.6.2`).
-/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Windows (floorQ)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

namespace LiveFees
variable {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω})
    (Tf : {ω : Ω // B.usable ω} → Half → Half → Query → BitVec 256)

/-- Concrete 8-kind R6 classifier on the serviced walk `(GD, B, ω)` (`R.13.5.2`, audit D6). -/
def r6Kind (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Option LiveKind :=
  if hi : i < Q - 6 then
    let snaps := states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)
    if First (snaps ⟨i, hi⟩) then some .seed
    else if Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i then some .suffix
    else if HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.M ω) (GD.hid ω) i then some .middle
    else if DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i then some .deep
    else if HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.Q ω) (GD.zavail ω) i then some .low
    else if HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i then some .upperS
    else none
  else none

/-- Concrete policy row assigned by the R6 classifier (`R.13.5.2`, audit D6). -/
def r6Row (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Fin 14 :=
  match r6Kind B GD ω i with
  | some k => k.row
  | none => 0

/-- Every classified step takes `k.row`. Unconditional (0 open premises). -/
theorem r6_kind_row (ω : {ω : Ω // B.usable ω}) (i : ℕ) (_hi : i < Q - 6) (k : LiveKind)
    (hk : r6Kind B GD ω i = some k) : r6Row B GD ω i = k.row := by
  unfold r6Row
  rw [hk]

/-- `starQuery = ⟨0, 255⟩` has low byte `255` and therefore cannot satisfy `Form` (which requires
low byte in `{1, 2, 231}`). Unconditional. -/
theorem not_form_starQuery (ω : {ω : Ω // B.usable ω}) : ¬ Form starQuery := by
  have hlow : starQuery.2.toNat % 256 = 255 := padQ_low
  exact (shape_disj (GD.Δ ω) (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))).2

/-- A `Star` step cannot simultaneously be a `First` (`Form`) read. Unconditional. -/
theorem not_first_of_star (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (hstar : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) :
    ¬ First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩) := by
  obtain ⟨es, k, rel, hrun⟩ := hstar
  intro hf
  have hsnap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask starQuery k, es), rel) := by
    change some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) = _
    rw [hrun]
  rw [hsnap] at hf
  exact not_form_starQuery B GD ω hf.1

def installedD0 (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then
    ind (∃ i < Q - 6, HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
      (B.suffix ⟨ω, hu⟩) (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i)
  else 0

def installedM (ω : Ω) (a' s' : Half) : ℚ := drawMids B ω a' s'

def installedA (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then
    ind (∃ i < Q - 6, HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
      (B.suffix ⟨ω, hu⟩) (GD.U ⟨ω, hu⟩) i)
  else 0

def installedStar (ω : Ω) (a' s' : Half) : ℚ := drawStars B ω a' s'

def installedH0 (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveH0 (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedZ (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveZ (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedHu (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveHu (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedJx (ω : Ω) : ℚ :=
  if hu : B.usable ω then liveJ (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedFee (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then rowFee (r6Row B GD ⟨ω, hu⟩) (Q - 6) else 0

/-- Unconditional `hJ` from the concrete R6 classifier (audit D6, 0 open premises). -/
theorem installed_hJ (ω : {ω : Ω // B.usable ω}) :
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      installedJx B GD ω.1 := by
  unfold installedJx liveJ kindCount J
  rw [dif_pos ω.2]
  have hcard :
      ((univ.filter (fun i : Fin (Q - 6) =>
        First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) i))).card : ℚ) =
      ∑ i : Fin (Q - 6),
        ind (First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) i)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ind
    split_ifs <;> simp
  rw [hcard, Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < Q - 6 := Finset.mem_range.mp hi
  congr 1
  apply propext
  unfold r6Kind
  rw [dif_pos hlt]
  by_cases hf : First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hlt⟩)
  · simp [hf]
  · simp only [hf, if_false]
    split_ifs <;> simp [hf]

/-- Unconditional `drawStars ≤ liveStar` via `not_first_of_star` (audit D6, 0 open premises). -/
theorem r6_star_le (hΔ : GD.Δ = B.layer) (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    drawStars B ω.1 a' s' ≤ liveStar (r6Kind B GD ω) (Q - 6) := by
  unfold drawStars starCount liveStar kindCount
  rw [dif_pos ω.2, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i hi => ?_
  have hlt : i < Q - 6 := Finset.mem_range.mp hi
  by_cases hs : Star (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i
  · have hs' : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i := by
      rw [hΔ]; exact hs
    have hnf := not_first_of_star B GD ω hlt hs'
    have hk : r6Kind B GD ω i = some .suffix := by
      unfold r6Kind
      rw [dif_pos hlt, if_neg hnf, if_pos hs']
    unfold ind
    rw [if_pos ⟨True.intro, hs⟩, if_pos hk]
  · unfold ind
    rw [if_neg (fun h => hs h.2)]
    split_ifs <;> norm_num

theorem installed_hD0 (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i) ≤ installedD0 B GD ω.1 a' s' := by
  unfold installedD0
  rw [dif_pos ω.2]

theorem installed_hM (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i) ≤ installedM B ω.1 a' s' := by
  unfold installedM drawMids
  rw [dif_pos ω.2]
  have hM : (B.gate ω a' s').M = GD.M ω := by rw [← hgate]; rfl
  have hH : (B.gate ω a' s').hid = GD.hid ω := by rw [← hgate]; rfl
  rw [hM, hH, ← hΔ]
  exact ind_hitMid_le_middleCount (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
    (GD.M ω) (GD.hid ω)

theorem installed_hA (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.U ω) i) ≤ installedA B GD ω.1 a' s' := by
  unfold installedA
  rw [dif_pos ω.2]

theorem hit_dq_mid_up_j_bounds (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : {ω : Ω // B.usable ω}) (a s : Half) :
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i) ≤ installedD0 B GD ω.1 a s ∧
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i) ≤ installedM B ω.1 a s ∧
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.U ω) i) ≤ installedA B GD ω.1 a s ∧
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      installedJx B GD ω.1 :=
  ⟨installed_hD0 B GD ω a s, installed_hM B GD Tf hΔ hgate ω a s,
    installed_hA B GD ω a s, installed_hJ B GD ω⟩

theorem installed_d0 (ω : Ω) (a' s' : Half) : 0 ≤ installedD0 B GD ω a' s' := by
  unfold installedD0; split_ifs; exact ind_nonneg _; exact le_rfl

theorem installed_m0 (ω : Ω) (a' s' : Half) : 0 ≤ installedM B ω a' s' := by
  unfold installedM drawMids; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

theorem installed_a0 (ω : Ω) (a' s' : Half) : 0 ≤ installedA B GD ω a' s' := by
  unfold installedA; split_ifs; exact ind_nonneg _; exact le_rfl

theorem installed_z0 (ω : Ω) (a' s' : Half) : 0 ≤ installedZ B GD ω a' s' := by
  unfold installedZ; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

theorem installed_j0 (ω : Ω) : 0 ≤ installedJx B GD ω := by
  unfold installedJx; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

/-- Unconditional pointwise budget via `ReaderLiveFees2752.budget_of_kinds` and `r6_star_le`
(`R.13.5.2`, audit D6, 0 open premises). -/
theorem installed_budget (hΔ : GD.Δ = B.layer) (ω : Ω) (a' s' : Half) :
    floorQ * installedJx B GD ω + installedH0 B GD ω a' s' +
      readerGamma' * installedZ B GD ω a' s' + installedHu B GD ω a' s' +
      floorQ * installedStar B ω a' s' ≤ installedFee B GD ω a' s' := by
  by_cases hu : B.usable ω
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee
    rw [dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu]
    have hfl : (0 : ℚ) ≤ floorQ := by unfold floorQ; norm_num
    have hst : floorQ * drawStars B ω a' s' ≤ floorQ * liveStar (r6Kind B GD ⟨ω, hu⟩) (Q - 6) :=
      mul_le_mul_of_nonneg_left (r6_star_le B GD hΔ ⟨ω, hu⟩ a' s') hfl
    have hbk := budget_of_kinds (r6Kind B GD ⟨ω, hu⟩) (r6Row B GD ⟨ω, hu⟩) (Q - 6)
      (r6_kind_row B GD ⟨ω, hu⟩)
    linarith
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee drawStars
    rw [dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu]
    norm_num

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eD` by applying `ReaderLiveFees2752.fibre_hits`
per location `l` and `ReaderLiveFees2752.eD_of` / `union_hits3`. -/
theorem eD_of_fibre_hits {L : Type} [Fintype L]
    (C V_fib : L → Type) [∀ l, Fintype (C l)] [∀ l, Fintype (V_fib l)]
    (e : ∀ l, (Ω × Half × Half) ≃ C l × V_fib l)
    (test hit : L → Ω → Half → Half → Prop) (rate : L → ℚ)
    (hr0 : ∀ l, 0 ≤ rate l)
    (hH : ∀ ω a' s', installedH0 B GD ω a' s' = ∑ l, rate l * ind (test l ω a' s'))
    (cover : ∀ ω a' s',
      (∃ hu : B.usable ω, ∃ i < Q - 6, HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.suffix ⟨ω, hu⟩) (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i) →
      ∃ l, test l ω a' s' ∧ hit l ω a' s')
    (indep : ∀ l c v v',
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      test l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1 ((e l).symm (c, v')).2.2)
    (count : ∀ l c v,
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      (∑ v', ind (hit l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1
        ((e l).symm (c, v')).2.2)) ≤ rate l * Fintype.card (V_fib l)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedD0 B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedH0 B GD ω a' s' := by
  refine eD_of (installedD0 B GD) (installedH0 B GD)
    (fun ω _ _ => ∃ hu : B.usable ω, ∃ i < Q - 6,
      HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
        (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i)
    test hit rate ?_ hH cover ?_
  · intro ω a' s'
    unfold installedD0
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      exact ind_le_one_of _ _ (fun h => ⟨hu, h⟩)
    · rw [dif_neg hu]
      exact ind_nonneg _
  · intro l
    rw [sum3_eq (fun ω a' s' => ind (test l ω a' s' ∧ hit l ω a' s')),
        sum3_eq (fun ω a' s' => rate l * ind (test l ω a' s'))]
    exact fibre_hits (e l) (fun x => test l x.1 x.2.1 x.2.2)
      (fun x => hit l x.1 x.2.1 x.2.2) (rate l) (hr0 l) (indep l) (count l)

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eM` by applying `ReaderLiveFees2752.fibre_hits`
per step `i : Fin (Q - 6)` with rate `readerGamma`. -/
theorem eM_of_fibre_hits
    (C V_fib : Fin (Q - 6) → Type) [∀ i, Fintype (C i)] [∀ i, Fintype (V_fib i)]
    (e : ∀ i, (Ω × Half × Half) ≃ C i × V_fib i)
    (test hit : Fin (Q - 6) → Ω → Half → Half → Prop)
    (hr0 : 0 ≤ readerGamma)
    (hZ : ∀ ω a' s', installedZ B GD ω a' s' = ∑ i : Fin (Q - 6), ind (test i ω a' s'))
    (hM_step : ∀ ω a' s' (i : Fin (Q - 6)),
      (∃ hu : B.usable ω, Mid (gridServiceP B.layer B.suffix ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.labels ⟨ω, hu⟩) (B.gate ⟨ω, hu⟩ a' s').M (B.gate ⟨ω, hu⟩ a' s').hid i.val) →
      test i ω a' s' ∧ hit i ω a' s')
    (indep : ∀ i c v v',
      test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
      test i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1 ((e i).symm (c, v')).2.2)
    (count : ∀ i c v,
      test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
      (∑ v', ind (hit i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1
        ((e i).symm (c, v')).2.2)) ≤ readerGamma * Fintype.card (V_fib i)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedM B ω a' s') ≤
      readerGamma * ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedZ B GD ω a' s' := by
  have hstep : ∀ ω a' s', installedM B ω a' s' ≤
      ∑ i : Fin (Q - 6), ind (test i ω a' s' ∧ hit i ω a' s') := by
    intro ω a' s'
    unfold installedM drawMids middleCount
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      refine Finset.sum_le_sum fun i _ => ind_le_one_of _ _ (fun h => hM_step ω a' s' i ⟨hu, h.2⟩)
    · rw [dif_neg hu]
      exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  calc (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedM B ω a' s')
      ≤ ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, ∑ i : Fin (Q - 6), ind (test i ω a' s' ∧ hit i ω a' s') :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun s' _ =>
          hstep ω a' s'
    _ = ∑ x : Ω × Half × Half, ∑ i : Fin (Q - 6), ind (test i x.1 x.2.1 x.2.2 ∧ hit i x.1 x.2.1 x.2.2) :=
        sum3_eq _
    _ = ∑ i : Fin (Q - 6), ∑ x : Ω × Half × Half, ind (test i x.1 x.2.1 x.2.2 ∧ hit i x.1 x.2.1 x.2.2) :=
        Finset.sum_comm
    _ ≤ ∑ i : Fin (Q - 6), ∑ x : Ω × Half × Half, readerGamma * ind (test i x.1 x.2.1 x.2.2) :=
        Finset.sum_le_sum fun i _ =>
          fibre_hits (e i) (fun x => test i x.1 x.2.1 x.2.2) (fun x => hit i x.1 x.2.1 x.2.2)
            readerGamma hr0 (indep i) (count i)
    _ = ∑ x : Ω × Half × Half, ∑ i : Fin (Q - 6), readerGamma * ind (test i x.1 x.2.1 x.2.2) :=
        Finset.sum_comm
    _ = readerGamma * ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedZ B GD ω a' s' := by
        rw [sum3_eq (installedZ B GD), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hZ x.1 x.2.1 x.2.2, Finset.mul_sum]

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eA` by applying `ReaderLiveFees2752.fibre_hits`
per location `l` and `ReaderLiveFees2752.eD_of` / `union_hits3`. -/
theorem eA_of_fibre_hits {L : Type} [Fintype L]
    (C V_fib : L → Type) [∀ l, Fintype (C l)] [∀ l, Fintype (V_fib l)]
    (e : ∀ l, (Ω × Half × Half) ≃ C l × V_fib l)
    (test hit : L → Ω → Half → Half → Prop) (rate : L → ℚ)
    (hr0 : ∀ l, 0 ≤ rate l)
    (hH : ∀ ω a' s', installedHu B GD ω a' s' = ∑ l, rate l * ind (test l ω a' s'))
    (cover : ∀ ω a' s',
      (∃ hu : B.usable ω, ∃ i < Q - 6, HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.suffix ⟨ω, hu⟩) (GD.U ⟨ω, hu⟩) i) →
      ∃ l, test l ω a' s' ∧ hit l ω a' s')
    (indep : ∀ l c v v',
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      test l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1 ((e l).symm (c, v')).2.2)
    (count : ∀ l c v,
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      (∑ v', ind (hit l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1
        ((e l).symm (c, v')).2.2)) ≤ rate l * Fintype.card (V_fib l)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedA B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedHu B GD ω a' s' := by
  refine eD_of (installedA B GD) (installedHu B GD)
    (fun ω _ _ => ∃ hu : B.usable ω, ∃ i < Q - 6,
      HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
        (GD.U ⟨ω, hu⟩) i)
    test hit rate ?_ hH cover ?_
  · intro ω a' s'
    unfold installedA
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      exact ind_le_one_of _ _ (fun h => ⟨hu, h⟩)
    · rw [dif_neg hu]
      exact ind_nonneg _
  · intro l
    rw [sum3_eq (fun ω a' s' => ind (test l ω a' s' ∧ hit l ω a' s')),
        sum3_eq (fun ω a' s' => rate l * ind (test l ω a' s'))]
    exact fibre_hits (e l) (fun x => test l x.1 x.2.1 x.2.2)
      (fun x => hit l x.1 x.2.1 x.2.2) (rate l) (hr0 l) (indep l) (count l)

/-! Necessary conditions for the three installed transfers.
See docs/reduction/InstalledChargeSupport2752.md. -/
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (rateC rateV rateP0)

private theorem classified_count_le (kind : ℕ → Option LiveKind) (n : ℕ)
    (k : LiveKind) (p : Prop) (hp : ∀ i < n, kind i = some k → p) :
    kindCount kind n k ≤ (n : ℚ) * ind p := by
  unfold kindCount
  calc
    _ ≤ ∑ _i ∈ range n, ind p :=
      sum_le_sum fun i hi => ind_le_one_of _ _ (hp i (mem_range.mp hi))
    _ = _ := by simp

private theorem r6_support (ω : {ω : Ω // B.usable ω}) (i : ℕ) (hi : i < Q - 6) :
    let k := r6Kind B GD ω i
    (k = some .middle → HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i) ∧
    (k = some .deep ∨ k = some .low → HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω)
      (B.suffix ω) (GD.Q ω) (GD.zavail ω) i) ∧
    (k = some .upperS → HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i) ∧
    k ≠ some .guard ∧ k ≠ some .upperI := by
  dsimp only [r6Kind, dif_pos hi]
  split_ifs <;> simp <;> first | assumption | exact Or.inl (by assumption)

theorem installedZ_le_M (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : Ω) (a s : Half) : installedZ B GD ω a s ≤ installedM B ω a s := by
  unfold installedZ installedM drawMids
  by_cases hu : B.usable ω
  · rw [dif_pos hu, dif_pos hu]
    let u : {ω // B.usable ω} := ⟨ω,hu⟩
    have hm : (B.gate u a s).M = GD.M u := by rw [← hgate]; rfl
    have hh : (B.gate u a s).hid = GD.hid u := by rw [← hgate]; rfl
    unfold liveZ kindCount middleCount
    rw [hm, hh, ← hΔ, Fin.sum_univ_eq_sum_range]
    refine sum_le_sum fun i hi => ind_le_one_of _ _ fun hk => ⟨True.intro, ?_⟩
    exact (hitMid_iff_mid (GD.Δ u) (B.labels u) (B.tree u) (B.suffix u)
      (GD.M u) (GD.hid u) i).mp ((r6_support B GD u i (mem_range.mp hi)).1 hk)
  · rw [dif_neg hu, dif_neg hu]

theorem installedH0_le_D (ω : Ω) (a s : Half) :
    installedH0 B GD ω a s ≤
      ((Uniform2754.Menu.m + floorQ) * ((Q - 6 : ℕ) : ℚ)) * installedD0 B GD ω a s := by
  unfold installedH0 installedD0
  by_cases hu : B.usable ω
  · rw [dif_pos hu, dif_pos hu]
    let u : {ω // B.usable ω} := ⟨ω,hu⟩
    let p := ∃ i < Q - 6, HitDQ (GD.Δ u) (B.labels u) (B.tree u) (B.suffix u)
      (GD.Q u) (GD.zavail u) i
    have hd := classified_count_le (r6Kind B GD u) (Q - 6) .deep p
      (fun i hi h => ⟨i,hi,(r6_support B GD u i hi).2.1 (.inl h)⟩)
    have hl := classified_count_le (r6Kind B GD u) (Q - 6) .low p
      (fun i hi h => ⟨i,hi,(r6_support B GD u i hi).2.1 (.inr h)⟩)
    have hg := classified_count_le (r6Kind B GD u) (Q - 6) .guard False
      (fun i hi => (r6_support B GD u i hi).2.2.2.1)
    simp only [ind, if_false, mul_zero] at hg
    unfold liveH0
    rw [add_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (add_le_of_le_of_nonpos
      (mul_le_mul_of_nonneg_left hd (by decide +kernel))
      (mul_nonpos_of_nonneg_of_nonpos (by decide +kernel) hg))
      (mul_le_mul_of_nonneg_left hl (by decide +kernel))
  · simp only [dif_neg hu, mul_zero, le_refl]

theorem installedHu_le_A (ω : Ω) (a s : Half) :
    installedHu B GD ω a s ≤ (rateP0 * ((Q - 6 : ℕ) : ℚ)) * installedA B GD ω a s := by
  unfold installedHu installedA
  by_cases hu : B.usable ω
  · rw [dif_pos hu, dif_pos hu]
    let u : {ω // B.usable ω} := ⟨ω,hu⟩
    have hs := classified_count_le (r6Kind B GD u) (Q - 6) .upperS
      (∃ i < Q - 6, HitUp (GD.Δ u) (B.labels u) (B.tree u) (B.suffix u) (GD.U u) i)
      (fun i hi h => ⟨i,hi,(r6_support B GD u i hi).2.2.1 h⟩)
    have hi := classified_count_le (r6Kind B GD u) (Q - 6) .upperI False
      (fun i h => (r6_support B GD u i h).2.2.2.2)
    simp only [ind, if_false, mul_zero] at hi
    unfold liveHu
    rw [mul_assoc]
    exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos (by decide +kernel) hi)
      (mul_le_mul_of_nonneg_left hs (by decide +kernel))
  · simp only [dif_neg hu, mul_zero, le_refl]

private theorem zero_of_transfer (X Y : Ω → Half → Half → ℚ) (c : ℚ)
    (hc : c < 1) (hx : ∀ ω a s, 0 ≤ X ω a s)
    (bound : ∀ ω a s, Y ω a s ≤ c * X ω a s)
    (transfer : (∑ ω, ∑ a, ∑ s, X ω a s) ≤ ∑ ω, ∑ a, ∑ s, Y ω a s) :
    (∑ ω, ∑ a, ∑ s, X ω a s) = 0 := by
  have hn : 0 ≤ ∑ ω, ∑ a, ∑ s, X ω a s :=
    sum_nonneg fun ω _ => sum_nonneg fun a _ => sum_nonneg fun s _ => hx ω a s
  refine le_antisymm (le_of_not_gt fun pos => ?_) hn
  have lt := mul_lt_mul_of_pos_right hc pos
  rw [one_mul] at lt
  apply (not_le_of_gt lt)
  refine transfer.trans ?_
  simp only [Finset.mul_sum]
  exact sum_le_sum fun ω _ => sum_le_sum fun a _ => sum_le_sum fun s _ => bound ω a s

theorem transfers_force_zero (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (hi : Q - 2 ≤ 2 ^ 127)
    (eD : (∑ ω, ∑ a, ∑ s, installedD0 B GD ω a s) ≤ ∑ ω, ∑ a, ∑ s, installedH0 B GD ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, installedM B ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, installedZ B GD ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, installedA B GD ω a s) ≤ ∑ ω, ∑ a, ∑ s, installedHu B GD ω a s) :
    (∑ ω, ∑ a, ∑ s, installedD0 B GD ω a s) = 0 ∧
    (∑ ω, ∑ a, ∑ s, installedM B ω a s) = 0 ∧
    (∑ ω, ∑ a, ∑ s, installedA B GD ω a s) = 0 := by
  have hn : ((Q - 6 : ℕ) : ℚ) ≤ 2^127 := by
    exact_mod_cast (show Q - 6 ≤ 2^127 by omega)
  refine ⟨zero_of_transfer _ _ _ ?_ (installed_d0 B GD) (installedH0_le_D B GD) eD,
    zero_of_transfer (installedM B) (fun ω a s => readerGamma * installedZ B GD ω a s)
      readerGamma (by decide +kernel) (installed_m0 B) ?_ ?_,
    zero_of_transfer _ _ _ ?_ (installed_a0 B GD) (installedHu_le_A B GD) eA⟩
  · exact (mul_le_mul_of_nonneg_left hn
      (show 0 ≤ Uniform2754.Menu.m + floorQ by decide +kernel)).trans_lt (by decide +kernel)
  · exact fun ω a s => mul_le_mul_of_nonneg_left
      (installedZ_le_M B GD Tf hΔ hgate ω a s) (by decide +kernel)
  · simpa only [Finset.mul_sum] using eM
  · exact (mul_le_mul_of_nonneg_left hn
      (show 0 ≤ rateP0 by decide +kernel)).trans_lt (by decide +kernel)

#print axioms installedZ_le_M
#print axioms installedH0_le_D
#print axioms installedHu_le_A
#print axioms transfers_force_zero

#print axioms r6_kind_row
#print axioms not_form_starQuery
#print axioms not_first_of_star
#print axioms installed_hJ
#print axioms r6_star_le
#print axioms installed_hD0
#print axioms installed_hM
#print axioms installed_hA
#print axioms hit_dq_mid_up_j_bounds
#print axioms installed_d0
#print axioms installed_m0
#print axioms installed_a0
#print axioms installed_z0
#print axioms installed_j0
#print axioms installed_budget
#print axioms eD_of_fibre_hits
#print axioms eM_of_fibre_hits
#print axioms eA_of_fibre_hits
end LiveFees
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
