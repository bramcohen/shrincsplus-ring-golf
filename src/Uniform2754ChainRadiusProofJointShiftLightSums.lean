import Uniform2754ChainRadiusProofJointShiftLightInvoice
import Uniform2754ChainRadiusProofJointShiftLightTotal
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
open Paired.RapidRank
namespace Later


def tagged (q : ℕ) (w : Window) : Prop :=
  valid w q ∧ w.tx ≤ 3 ∧ w.ty ≤ 3 ∧ w.tz ≤ 3 ∧
    (w.x=0 → w.tx=0) ∧ (w.y=0 → w.ty=0) ∧ (w.z=0 → w.tz=0)

theorem nextTagged (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F G : Paired.Duty.Numeric.Kernel) (n : ℕ) (hw : tagged q w)
    (hg : ∀ a x, tagged q x → F a true x ≤ G a true x) :
    vectorCost C u b q w i j M F n ≤ vectorCost C u b q w i j M G n := by
  unfold vectorCost
  split
  · next h =>
    refine Nat.mul_le_mul_left _ (sum_le_sum fun s hs => sum_le_sum fun a _ =>
      sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hg _ _ ?_))
    have hh := mem_range.mp hs
    have ht := t.isLt
    simp only [tagged,valid,Paired.Duty.fullStep] at *
    split_ifs <;> omega
  exact le_rfl

abbrev Table := ℕ → Paired.Duty.Numeric.Kernel
def tableStep (C u q : ℕ) (T : Table) (m : ℕ) (i : Bool) (w : Window) :=
  let b := 7-(m+1)
  ∑ n ∈ range (q+1), vectorCost C u b q w i true (incomingWord u b q w) (T m) n

structure TableOK (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) (T : Table) : Prop where
  first : ∀ i w, tagged q w → F i true w ≤ T 0 i true w
  later : ∀ m < 6, ∀ i w, tagged q w → tableStep C u q T m i w ≤ T (m+1) i true w

theorem tableBound {C u q : ℕ} {F : Paired.Duty.Numeric.Kernel} {T : Table}
    (h : TableOK C u q F T) (m : ℕ) (hm : m≤6) :
    ∀ i w, tagged q w → walk C u q F m i true w ≤ T m i true w := by
  induction m with
  | zero => exact h.first
  | succ m ih =>
    intro i w hw
    refine le_trans ?_ (h.later m hm i w hw)
    simp only [walk,tableStep]
    exact sum_le_sum fun _ _ => nextTagged _ _ _ _ _ _ _ _ _ _ _ hw (ih (by omega))

#print axioms tableBound
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
