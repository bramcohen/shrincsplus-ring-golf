import Uniform2754LightCountPrefix
import Uniform2754LightCountBridge
import Uniform2754LightMarkedPrefix

/-! UNTESTED. Only the selected prefix slice and its one wild count enter the numerical comparison. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

open _root_.Uniform2754.LightCountBill

def labelView (f : Window → ℕ) (k x : ℕ) : Labels :=
  fun y z a c d => f ⟨k,x,y,z,a,c,d⟩

theorem markedPrefixTile_eq (t : Fin 28) (cuts : Thresholds) (first : Window → ℕ)
    (b : ℕ) (i : Fin 3) (T W : FitMenu.WeightTable) (k x : ℕ) :
    markedPrefixTile t cuts first b i T W k x =
      let A := TicketInputs.ofGrid t cuts first (fun _ _ _ _ => 0)
      let counts := labelView (A.ordinary i (b-1)) k x
      let wild := A.wild i (b-1) k
      if b = 7 then prefixSum (t.val+1) k x counts wild (labelView first k x)
      else ticketSum (den (Event.width i) b) (16*radix b) (t.val+1) k x counts wild
        (FitMenu.countView T k x) (FitMenu.priceView W k x) := by
  by_cases last : b = 7
  · simp only [markedPrefixTile, if_pos last]
    <;> rfl
  · simp only [markedPrefixTile, if_neg last, ← FitMenu.foldedPass_eq]
    <;> rfl

#print axioms markedPrefixTile_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
