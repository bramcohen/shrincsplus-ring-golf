import Uniform2754ChainRadiusProofJointShiftLightSplitMenu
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


def advance (w : Window) (E L : ℕ) : Window := {w with k := w.k+E+L}

theorem surfaceEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    surfaceFlags n d w E L = surfaceFlags n d (advance w E L) 0 0 := by
  unfold surfaceFlags
  apply Finset.ext
  intro f
  rw [Finset.mem_filter,Finset.mem_filter]
  rfl

theorem profileEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    upperProfile n d w E L = upperProfile n d (advance w E L) 0 0 := by
  funext f
  simp [upperProfile,advance,Nat.sub_sub]

theorem splitSum (n : ℕ) (d : Fin 4) (w : Window) (b A : ℕ) (I : Finset Mask)
    (V : Mask → ℕ) (F : Mask → OwnerFee) :
    (∑ m ∈ I,V m * splitLanes n d w 0 0 b A (F m)) =
      splitLanes n d w 0 0 b A (fun p t a D k => ∑ m ∈ I,V m * F m p t a D k) := by
  simp only [splitLanes,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

def cached (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  splitLanes n d w 0 0 (n-w.k) w.x (chosenFees R n d m r (n-w.k) s w.x)

def contracted (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := advance w E L
  ∑ s ∈ range (populationSize w.k H+1),
    ∑ m ∈ Paired.Duty.selected d inc fst,
      let l := Partial.due inc d m
      weight C (Event.width i) w.k H n (n-z.k) (E+L) s l m *
        cached R n d z s m l.card

theorem contractedEq (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    envelope C R i n d inc fst w E L = contracted C R i n d inc fst w E L := by
  have eb : n-w.k-E-L = n-(advance w E L).k := by simp [advance,Nat.sub_sub]
  simp only [envelope,contracted,cached,eb,surfaceEq n d w E L,profileEq n d w E L,splitLanesEq]
  refine sum_congr rfl fun s _ => ?_
  symm
  exact splitSum n d (advance w E L) _ _ _ (fun m =>
    weight C (Event.width i) w.k (fun a => if a then L else E) n (n-(advance w E L).k)
      (E+L) s (Partial.due inc d m) m)
    (fun m => chosenFees R n d m (Partial.due inc d m).card (n-(advance w E L).k) s w.x)

#print axioms contractedEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
