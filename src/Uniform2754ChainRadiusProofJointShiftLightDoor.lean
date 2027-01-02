import Uniform2754ChainRadiusProofJointShiftLightCeiling
import Uniform2754ChainRadiusProofJointShiftLightHotCap
import Uniform2754ChainRadiusProofJointShiftLightCaps
import Uniform2754ChainRadiusProofJointShiftLightSums
import Uniform2754ChainRadiusProofJointShiftLightTable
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
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk



def upperSolo (s A : ℕ) :=
  let p := 1-s
  sumTo (fun t =>
    if t ≤ A ∧ p+A ≤ 3-s+t then
      sumTo (fun k =>
        let h := 1+A-t-k
        17^(3-s-A) *
          (17^A * rates s (t-1) h +
           17^A * rates s t h)) 3
    else 0) (p+1)


theorem upperSoloLe (d : Fin 4) (w : Window) :
    leanSolo d w ≤ upperSolo w.k w.x := by
  simp only [leanSolo,upperSolo,sumTo_eq]
  refine sum_le_sum fun t _ => ?_
  split
  · exact sum_le_sum fun k _ =>
      Nat.mul_le_mul (coldLe _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_right _ (hotLe _ _ _ _ _))
        (Nat.mul_le_mul_right _ (hotLe _ _ _ _ _)))
  exact le_rfl

theorem rowAgeBudget : ∀ s : Fin 2, ∀ A : Fin 4, s.val+A.val ≤ 3 →
    upperSolo s A * (if s.val=0 then 10^17 else 10^14) ≤ gridUnit := by
  decide +kernel

#print axioms upperSoloLe
#print axioms rowAgeBudget
end WideFinal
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
open Paired.RapidRank
namespace Later


open WideFinal

def upperEntry (w : Window) (x : ℕ) :=
  let E := x%4
  let L := x/4
  let s := w.k+E+L
  if w.k+w.x+E+L ≤ 3 ∧ s≤1 then
    rowWeight 3 16 w x * (8 * looseMask w.k E L * upperSolo s w.x)
  else 0

theorem upperEntryLe (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :
    ceilingTerm i d w x ≤ upperEntry w x := by
  unfold ceilingTerm upperEntry
  dsimp only [WideFinal.advance]
  split
  · have g := upperSoloLe d (WideFinal.advance w (x%4) (x/4))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)
  exact le_rfl

def restricted (w : Window) := upperEntry w 0 + upperEntry w 1 + upperEntry w 4

theorem restrictThree (i : Fin 3) (d : Fin 4) (w : Window) :
    ceilingThree i d false false w ≤ restricted w := by
  change sumTo _ _ ≤ _
  rw [sumTo_eq]
  refine le_trans (sum_le_sum (fun x _ => upperEntryLe i d w x)) ?_
  have e : ({0,1,4} : Finset ℕ) ⊆ range 16 := by decide
  rw [← sum_subset e (f:=upperEntry w) (by
    intro x _ h
    simp only [mem_insert,mem_singleton] at h
    unfold upperEntry
    dsimp only
    rw [if_neg (by omega)])]
  simp [restricted,add_assoc]

def taggedCap (k : ℕ) :=
  if k=0 then rowUnit gridUnit 3 / 10^15 else
  if k=1 then rowUnit gridUnit 3 / 10^14 else 0

#print axioms restrictThree
end Later
end Reuse
end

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
open Paired.RapidRank
namespace Later


set_option maxRecDepth 44000
set_option maxHeartbeats 7500000

theorem allSeven : ∀ k : Fin 2, ∀ x y z ty tz : Fin 4,
    k.val+x.val+y.val+z.val ≤ 3 → (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
    restricted ⟨k,x,y,z,0,ty,tz⟩ ≤ taggedCap k := by decide +kernel

theorem allReady (w : Window) (hw : tagged 3 w) : restricted w ≤ taggedCap w.k := by
  by_cases h : w.k<2
  · unfold tagged valid at hw
    exact allSeven ⟨w.k,h⟩ ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩
      ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩ (by exact hw.1) hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  simp only [restricted,upperEntry,show ¬w.k+0%4+0/4≤1 by omega,
    show ¬w.k+1%4+1/4≤1 by omega,and_false,if_false,
    zero_add,Nat.zero_le]

#print axioms allReady
end Later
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
open Paired.RapidRank
namespace Later



def seedCap (h : Bool) (w : Window) := if h then 0 else taggedCap w.k

theorem seedLe (i : Fin 3) (d : Fin 4) (h : Bool) (w : Window) (hw : tagged 3 w) :
    ceilingThree i d h false w ≤ seedCap h w := by
  cases h
  · exact (restrictThree i d w).trans (allReady w hw)
  exact le_rfl

theorem threeDoor (i : Fin 3) (d : Fin 4) (T : Table)
    (h : ∀ a w, tagged 3 w → seedCap a w ≤ T 0 a true w)
    (s : ∀ m < 6, ∀ a w, tagged 3 w →
      tableStep 5 (Event.width i) 3 T m a w ≤ T (m+1) a true w) :
    TableOK 5 (Event.width i) 3 (fun a _ w => ceilingThree i d a false w) T :=
  ⟨fun a w hw => (seedLe i d a w hw).trans (h a w hw),s⟩

#print axioms threeDoor
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
