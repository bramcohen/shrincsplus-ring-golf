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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
