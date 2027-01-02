import Uniform2754ChainRadiusProofJointShiftLightStore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open WarmCore.Token
local notation "columnMass" => WarmCore.Intake.Light.gross
local notation "legalMass" => WarmCore.Intake.Light.eligible
theorem atMost (f : ℕ → ℕ) (n j : ℕ) (hj : j<n) : f j ≤ accumulate f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accumulate]
    by_cases he : j=n
    · rw [he]
      exact Nat.le_add_left _ _
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

def jointSource (W : Population) (D : ℕ → ℕ) : Population :=
  fun k x y z a b c => W k x y z a b c + D k

theorem grossEnough (q : ℕ) (W : Population) (D : ℕ → ℕ) (k : ℕ)
    (h : columnMass (legalMass W) q k + D k < 2^192) :
    fitsColumn q (jointSource W D) k = true := by
  simp only [fitsColumn,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro x hx y hy a ha b hb z hz t ht
  refine lt_of_le_of_lt (Nat.add_le_add_right ?_ (D k)) h
  unfold WarmCore.Intake.Light.gross
  refine le_trans ?_ (atMost _ _ x hx)
  refine le_trans ?_ (atMost _ _ y hy)
  refine le_trans ?_ (atMost _ _ z hz)
  refine le_trans ?_ (atMost _ _ a (by omega))
  refine le_trans ?_ (atMost _ _ b hb)
  refine le_trans ?_ (atMost _ _ t ht)
  simp only [WarmCore.Intake.Light.eligible,if_neg (show ¬x<a by omega),le_refl]

theorem grossAll (q : ℕ) (W : Population) (D : ℕ → ℕ) (L : List ℕ)
    (hf : (List.range (q+1)).map (columnMass (legalMass W) q) = L)
    (h : ∀ j : Fin (q+1), L[j.val]! + D j.val < 2^192) :
    ∀ k ≤ q, fitsColumn q (jointSource W D) k = true := by
  intro k hk
  apply grossEnough
  have v := h ⟨k,by omega⟩
  rw [←hf] at v
  simpa [getElem!_pos,show k<q+1 by omega] using v

#print axioms grossAll
end Reuse
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open WarmCore.Intake.Light.Stream (Saved)
open WarmCore.Intake.Light (Setup)
def warmSource (S : Setup) (j : ℕ) := asMarked (jointSource (S.state j) (S.old j))

def HasLight (S : Setup) (j : ℕ) :=
  Stored S.q (warmSource S j) (encodeYoung S.q (warmSource S j))

theorem fromSaved {S : Setup} {j : ℕ} {W : Population} {D : ℕ → ℕ} {L : List ℕ}
    (r : Saved S j W D)
    (hf : (List.range (S.q+1)).map
      (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible W) S.q) = L)
    (h : ∀ k : Fin (S.q+1), L[k.val]! + D k.val < 2^192 := by decide +kernel) :
    HasLight S j := by
  unfold HasLight warmSource
  rw [←r.seen,←r.costs]
  exact columnStored _ _ (grossAll _ _ _ _ hf h)

theorem fromSmall {S : Setup} {j : ℕ} {W : Population} {D : ℕ → ℕ}
    (r : Saved S j W D)
    (h : ∀ k : Fin (S.q+1), fitsColumn S.q (jointSource W D) k.val = true) :
    HasLight S j := by
  unfold HasLight warmSource
  rw [←r.seen,←r.costs]
  exact columnStored _ _ (fun k hk => h ⟨k,by omega⟩)

theorem prepared {D : Books} {q e t : ℕ} (i : Fin 3) (j h : ℕ)
    (r : HasLight (binding D (Event.width i) q e t) j)
    (hg : Guard (Event.width i) (j+1) h) (hq : q ≤ 28) (hj : j < 6)
    (C R : ℕ) (d : Fin 4) :
    let v := prescribed D (Event.width i) q e t j
    lightStage C R h i q d ⟨j+1,by omega⟩ (encodeYoung q v) =
      groupedStage C R i q d ⟨j+1,by omega⟩ v := by
  exact lightStageEq C R h i q d ⟨j+1, by omega⟩ _ _ hq hg r

#print axioms prepared
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
