import Uniform2754ChainRadiusProofJointShiftLightSixEntryFix
import Uniform2754ChainRadiusProofJointShiftLightSixWideTally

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


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
namespace Six

namespace TaggedOK
open WideFinal.SmallLane
/-- An entry price can be shared by all widths and all windows with
    the same k. Use the grouped due evaluator only above five lanes. -/
def panelPrice (Z : WideFinal.SmallLane.Panel) (k e l : ℕ) (off : Bool) :=
  if e+l ≤ 5 then WideFinal.SmallLane.collect Z k e l off
  else WideFinal.SmallLane.wideTally Z k e l off

theorem collectAt_eq_panelPrice (i : Fin 3) (Z : WideFinal.SmallLane.Panel)
    (k e l : ℕ) (off : Bool) :
    WideFinal.SmallLane.collectAt i Z k e l off = panelPrice Z k e l off := by
  unfold panelPrice
  split
  · next h => exact WideFinal.SmallLane.collectAt_eq i Z k e l off h
  · next h => exact WideFinal.SmallLane.collectAt_eq_wideTally i Z k e l off h

def panelTotal (q : ℕ) (Z : WideFinal.SmallLane.Panel) (off : Bool) (w : Window) :=
  sumTo (fun l => sumTo (fun e =>
    rowWeight q 16 w (e+(q+1)*l) * panelPrice Z w.k e l off)
    (entrySpan q w-l)) (entrySpan q w)

theorem entryTriangle_eq_panelTotal (i : Fin 3) (q : ℕ) (Z : WideFinal.SmallLane.Panel)
    (off : Bool) (w : Window) :
    entryTriangle i q Z off w = panelTotal q Z off w := by
  simp only [entryTriangle,panelTotal,sumTo_eq]
  refine sum_congr rfl fun l _ => sum_congr rfl fun e he => ?_
  have inside := mem_range.mp he
  unfold entrySpan at inside
  have h2 := le_max_left 2 w.x
  have hx := le_max_right 2 w.x
  have small : e < q+1 := by omega
  have good : w.k+e+l+2 ≤ q ∧ w.k+w.x+e+l ≤ q := by omega
  unfold collectRowAt
  dsimp only
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt small,zero_add,
    if_pos good,collectAt_eq_panelPrice] <;> rfl

/-- A single certificate covers all three event widths. -/
theorem readyEndAt_of_panel {q : ℕ} {Z : WideFinal.SmallLane.Panel} {V : CountFee}
    (pay : ∀ off w, tagged q w → panelTotal q Z off w ≤ V off w.k) :
    ∀ i : Fin 3, ReadyEndAt i q Z V := by
  intro i
  apply readyEndAt_of_triangle
  intro off w hw
  rw [entryTriangle_eq_panelTotal]
  exact pay off w hw

#print axioms readyEndAt_of_panel
end TaggedOK
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
