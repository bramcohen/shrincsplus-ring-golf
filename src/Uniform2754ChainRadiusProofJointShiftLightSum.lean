import Uniform2754ChainRadiusProofJointShiftLightChoice
import Uniform2754ChainRadiusProofJointShiftMasks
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




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000



def multiply (x : ℕ) (y : Unit → ℕ) := if x=0 then 0 else x * y ()

theorem multiplyEq (x : ℕ) (y : Unit → ℕ) : multiply x y = x * y () := by
  unfold multiply
  split
  · next e => rw [e,zero_mul]
  rfl

def column (n : ℕ) (d : Fin 4) (w : Window) (F : OwnerFee) :=
  let b := n-w.k
  sumTo (fun p => sumTo (fun t =>
    if t ≤ w.x ∧ p+w.x ≤ b+t then
      sumTo (fun D => sumTo (fun k =>
        multiply (coldLane n d w (p-t) (D-k)) (fun _ =>
          multiply (hotLane n d w t k false) (fun _ => F p t false D k) +
          multiply (hotLane n d w t k true) (fun _ => F p t true D k))) (D+1)) (b-p+1)
    else 0) (p+1)) (min 25 b+1)

theorem columnEq (n : ℕ) (d : Fin 4) (w : Window) (F : OwnerFee) :
    column n d w F = splitLanes n d w 0 0 (n-w.k) w.x F := by
  simp only [column,sumTo_eq,splitLanes,admissibleAges,sum_filter,multiplyEq,coldEq,hotEq,quietEq]

def contractTable (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  column n d w (chosenFees R n d m r (n-w.k) s w.x)

theorem contractTableEq (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    contractTable R n d w s m r = cached R n d w s m r := by
  rw [contractTable,columnEq];rfl

def sharedMenu (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let z := advance w E L
  let H := fun t : Bool => if t then L else E
  let I := Paired.Duty.selected d inc fst
  sumTo (fun s =>
    ∑ x ∈ I.image (frontKey d inc),
      multiply (∑ m ∈ I.filter (fun m => frontKey d inc m = x),
        weight C (Event.width i) w.k H n (n-z.k) (E+L) s (Partial.due inc d m) m)
        (fun _ => contractTable R n d z s x.2 x.1)) (populationSize w.k H+1)

theorem sharedMenuEq (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    sharedMenu C R i n d inc fst w E L = contracted C R i n d inc fst w E L := by
  simp only [sharedMenu,sumTo_eq,multiplyEq,contractTableEq,cached,contracted]
  refine sum_congr rfl fun s _ => ?_
  let I := Paired.Duty.selected d inc fst
  rw [←sum_fiberwise_of_maps_to (s:=I) (t:=I.image (frontKey d inc)) (g:=frontKey d inc)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [←(mem_filter.mp hm).2,sameFees R n d m]
  rfl

#print axioms sharedMenuEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
