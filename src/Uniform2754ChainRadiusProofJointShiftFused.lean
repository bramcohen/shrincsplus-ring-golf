import Uniform2754ChainRadiusProofJointShiftFlags
import Uniform2754ChainRadiusProofJointShiftRowValue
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

open PhysicalSum.ChainRim.Temperature (Current)


def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) :
    sumTo f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => rw [sumTo,ih,sum_range_succ]

def four (f : Fin 4 → ℕ) := f 0 + f 1 + f 2 + f 3

def menuFour (n : ℕ) (w : Window) (E L : ℕ) (f : Fin 4 → Flags → ℕ) :=
  four fun d => flagsMax n d w E L (f d)

def fused (u n : ℕ) (w : Window) (f : ℕ → ℕ → Fin 4 → Flags → ℕ) :=
  sumTo (fun j =>
    let z := rowWeight n u w j
    if z = 0 then 0 else
    let E := j%(n+1)
    let L := j/(n+1)
    z * menuFour n w E L (f E L)) ((n+1)^2)

def prices (R : ℕ) (i : Fin 3) (n : ℕ) (inc fst : Bool) (w : Window) :=
  fun E L d => flagCost R i n d inc fst w E L

theorem fusedEq (R : ℕ) (i : Fin 3) (n : ℕ) (inc fst : Bool) (w : Window) :
    fused (Event.width i) n w (prices R i n inc fst w) =
      ∑ d : Fin 4, rowPrice R i n d inc fst w := by
  simp only [fused,sumTo_eq,rowPrice]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum]
  split
  · next hz => rw [hz,zero_mul]
  simp only [menuFour,four,flagsMaxEq,prices,menuInteger,Fin.sum_univ_four]
#print axioms fusedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
