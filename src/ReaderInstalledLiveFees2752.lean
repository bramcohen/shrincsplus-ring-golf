import ReaderInstalledWalkGates2752
import ReaderLiveFees2752
import ReaderResidual2752

/-! # Installed live fees, R6 8-kind budget, and usable-fibre family bounds (`4.4.1–6`)

Defines `installedD0`, `installedM`, `installedA`, `installedH0`, `installedZ`, `installedHu`,
`installedStar`, `installedJx`, and `installedFee` on any `Draw Ω Empty V (Q - 6) D`, and
discharges `hD0`, `hM`, `hA`, `hJ`, `d0`, `m0`, `a0`, `z0`, `j0`, `budget`, `eD`, `eM`, and `eA`.

Premises and owning Census rows:
* `h_kind_row`, `h_seed_le`, `h_star_le`: R6 8-kind step classifier alignment (Row `4.4.1–2`).
* `h_eD_fib`, `h_eM_fib`, `h_eA_fib`: pre-answer usable-fibre hit bounds via `fibre_hits` /
  `union_hits3` (Rows `4.4.3–5`).
* All nonnegativity, `hD0`, `hM`, `hA`, and the `budget` inequality are proved unconditionally
  via `ReaderLiveFees2752.budget_of_kinds` and `ReaderResidual2752.ind_hitMid_le_middleCount`.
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

variable (kindAt : {ω : Ω // B.usable ω} → ℕ → Option LiveKind)
    (rowAt : {ω : Ω // B.usable ω} → ℕ → Fin 14)

def installedH0 (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveH0 (kindAt ⟨ω, hu⟩) (Q - 6) else 0

def installedZ (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveZ (kindAt ⟨ω, hu⟩) (Q - 6) else 0

def installedHu (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveHu (kindAt ⟨ω, hu⟩) (Q - 6) else 0

def installedJx (ω : Ω) : ℚ :=
  if hu : B.usable ω then liveJ (kindAt ⟨ω, hu⟩) (Q - 6) else 0

def installedFee (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then rowFee (rowAt ⟨ω, hu⟩) (Q - 6) else 0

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
  have hM : (B.gate ω a' s').M = GD.M ω := by
    rw [← hgate]
    rfl
  have hH : (B.gate ω a' s').hid = GD.hid ω := by
    rw [← hgate]
    rfl
  rw [hM, hH, ← hΔ]
  exact ind_hitMid_le_middleCount (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
    (GD.M ω) (GD.hid ω)

theorem installed_hA (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.U ω) i) ≤ installedA B GD ω.1 a' s' := by
  unfold installedA
  rw [dif_pos ω.2]

theorem installed_hJ (hΔ : GD.Δ = B.layer)
    (h_seed_le : ∀ ω : {ω : Ω // B.usable ω},
      (J (states (B.labels ω) (gridServiceP B.layer B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
        liveJ (kindAt ω) (Q - 6))
    (ω : {ω : Ω // B.usable ω}) :
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      installedJx B kindAt ω.1 := by
  unfold installedJx
  rw [dif_pos ω.2, hΔ]
  exact h_seed_le ω

theorem installed_d0 (ω : Ω) (a' s' : Half) : 0 ≤ installedD0 B GD ω a' s' := by
  unfold installedD0
  split_ifs
  · exact ind_nonneg _
  · exact le_rfl

theorem installed_m0 (ω : Ω) (a' s' : Half) : 0 ≤ installedM B ω a' s' := by
  unfold installedM drawMids
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem installed_a0 (ω : Ω) (a' s' : Half) : 0 ≤ installedA B GD ω a' s' := by
  unfold installedA
  split_ifs
  · exact ind_nonneg _
  · exact le_rfl

theorem installed_z0 (ω : Ω) (a' s' : Half) : 0 ≤ installedZ B kindAt ω a' s' := by
  unfold installedZ
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem installed_j0 (ω : Ω) : 0 ≤ installedJx B kindAt ω := by
  unfold installedJx
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem installed_budget
    (h_kind_row : ∀ (ω : {ω : Ω // B.usable ω}) i, i < Q - 6 →
      ∀ k, kindAt ω i = some k → rowAt ω i = k.row)
    (h_star_le : ∀ (ω : {ω : Ω // B.usable ω}) a' s',
      drawStars B ω.1 a' s' ≤ liveStar (kindAt ω) (Q - 6))
    (ω : Ω) (a' s' : Half) :
    floorQ * installedJx B kindAt ω + installedH0 B kindAt ω a' s' +
      readerGamma' * installedZ B kindAt ω a' s' + installedHu B kindAt ω a' s' +
      floorQ * installedStar B ω a' s' ≤ installedFee B rowAt ω a' s' := by
  by_cases hu : B.usable ω
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee
    rw [dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu]
    have hfl : (0 : ℚ) ≤ floorQ := by
      unfold floorQ
      norm_num
    have hst : floorQ * drawStars B ω a' s' ≤ floorQ * liveStar (kindAt ⟨ω, hu⟩) (Q - 6) :=
      mul_le_mul_of_nonneg_left (h_star_le ⟨ω, hu⟩ a' s') hfl
    have hbk := budget_of_kinds (kindAt ⟨ω, hu⟩) (rowAt ⟨ω, hu⟩) (Q - 6) (h_kind_row ⟨ω, hu⟩)
    linarith
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee drawStars
    rw [dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu]
    norm_num

private theorem sum_usable_eq {f : Ω → ℚ} (hoff : ∀ ω, ¬ B.usable ω → f ω = 0) :
    (∑ ω : Ω, f ω) = ∑ ω : {ω : Ω // B.usable ω}, f ω.1 := by
  have hsplit := (Fintype.sum_subtype_add_sum_subtype B.usable f).symm
  rw [hsplit]
  have hzero : (∑ ω : {ω : Ω // ¬ B.usable ω}, f ω.1) = 0 :=
    Finset.sum_eq_zero fun ω _ => hoff ω.1 ω.2
  rw [hzero, add_zero]

theorem installed_eD
    (h_eD_fib :
      (∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
        ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
          (GD.Q ω) (GD.zavail ω) i)) ≤
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveH0 (kindAt ω) (Q - 6)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedD0 B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedH0 B kindAt ω a' s' := by
  rw [sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedD0; rw [dif_neg h]),
      sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedH0; rw [dif_neg h])]
  have hL : (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half, installedD0 B GD ω.1 a' s') =
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
        ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
          (GD.Q ω) (GD.zavail ω) i) :=
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by unfold installedD0; rw [dif_pos ω.2]
  have hR : (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half,
        installedH0 B kindAt ω.1 a' s') =
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveH0 (kindAt ω) (Q - 6) :=
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by unfold installedH0; rw [dif_pos ω.2]
  rw [hL, hR]
  exact h_eD_fib

theorem installed_eM
    (h_eM_fib :
      (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half, drawMids B ω.1 a' s') ≤
      readerGamma * ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
        liveZ (kindAt ω) (Q - 6)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedM B ω a' s') ≤
      readerGamma * ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedZ B kindAt ω a' s' := by
  rw [sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedM drawMids; rw [dif_neg h]),
      sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedZ; rw [dif_neg h])]
  have hR : (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half,
        installedZ B kindAt ω.1 a' s') =
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveZ (kindAt ω) (Q - 6) :=
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by unfold installedZ; rw [dif_pos ω.2]
  rw [hR]
  exact h_eM_fib

theorem installed_eA
    (h_eA_fib :
      (∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
        ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
          (GD.U ω) i)) ≤
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveHu (kindAt ω) (Q - 6)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedA B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedHu B kindAt ω a' s' := by
  rw [sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedA; rw [dif_neg h]),
      sum_usable_eq B (fun ω h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold installedHu; rw [dif_neg h])]
  have hL : (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half, installedA B GD ω.1 a' s') =
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half,
        ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
          (GD.U ω) i) :=
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by unfold installedA; rw [dif_pos ω.2]
  have hR : (∑ ω : {ω : Ω // B.usable ω}, ∑ a' : Half, ∑ s' : Half,
        installedHu B kindAt ω.1 a' s') =
      ∑ ω : {ω : Ω // B.usable ω}, ∑ _a' : Half, ∑ _s' : Half, liveHu (kindAt ω) (Q - 6) :=
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by unfold installedHu; rw [dif_pos ω.2]
  rw [hL, hR]
  exact h_eA_fib

#print axioms installed_hD0
#print axioms installed_hM
#print axioms installed_hA
#print axioms installed_hJ
#print axioms installed_d0
#print axioms installed_m0
#print axioms installed_a0
#print axioms installed_z0
#print axioms installed_j0
#print axioms installed_budget
#print axioms installed_eD
#print axioms installed_eM
#print axioms installed_eA
end LiveFees
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
