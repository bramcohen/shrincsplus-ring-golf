import Uniform2754ChainRadiusProofJointShiftLightContract
import Uniform2754ChainRadiusProofJointShiftMenu
import Uniform2754ChainRadiusProofJointShiftRow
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



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight

open PhysicalSum.ChainRim.Temperature (Current)


def boolMax : (n : ℕ) → ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | n+1, f => max (boolMax n (fun v => f (Fin.cons false v)))
      (boolMax n (fun v => f (Fin.cons true v)))

theorem boolMax_le {n : ℕ} {f : (Fin n → Bool) → ℕ} {r : ℕ} :
    boolMax n f ≤ r ↔ ∀ x, f x ≤ r := by
  induction n with
  | zero =>
    rw [boolMax]
    constructor
    · intro h x
      rwa [Subsingleton.elim x (fun _ => false)]
    · intro h
      exact h _
  | succ n ih =>
    rw [boolMax,max_le_iff,ih,ih]
    constructor
    · intro h x
      have h1 : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
        funext i
        cases i using Fin.cases <;> simp
      rw [←h1]
      cases x 0
      · exact h.1 _
      exact h.2 _
    · intro h
      exact ⟨fun _ => h _,fun _ => h _⟩

def okFlag (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) : Bool :=
  @decide (billFlag n d w E L f) (by unfold billFlag legalFlag permitted; infer_instance)

theorem flagYes (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) :
    okFlag n d w E L f = true ↔ billFlag n d w E L f := by
  unfold okFlag
  exact @decide_eq_true_iff (billFlag n d w E L f) (by unfold billFlag legalFlag permitted; infer_instance)

def flagsMax (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags → ℕ) :=
  boolMax 6 fun a => if okFlag n d w E L a then f a else 0

theorem flagsMaxEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags → ℕ) :
    flagsMax n d w E L f = ((univ : Finset Flags).filter (billFlag n d w E L)).sup f := by
  apply le_antisymm
  · refine boolMax_le.mpr fun a => ?_
    split
    · next ha => exact le_sup (f:=f) (mem_filter.mpr ⟨mem_univ _,(flagYes ..).mp ha⟩)
    exact Nat.zero_le _
  refine Finset.sup_le fun a ha => ?_
  have h := (flagYes ..).mpr (mem_filter.mp ha).2
  unfold flagsMax
  apply le_trans _ (boolMax_le.mp le_rfl a)
  simp [h]
#print axioms flagsMaxEq
end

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

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000


def chooseMax (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ)
    {m : ℕ} (pick : (Fin m → Bool) → Flags) (F : Flags → ℕ) :=
  boolMax m fun a => if okFlag n d w E L (pick a) then F (pick a) else 0

theorem chooseEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ)
    {m : ℕ} (pick : (Fin m → Bool) → Flags) (F : Flags → ℕ) :
    chooseMax n d w E L pick F = (choices n d w E L pick).sup (fun a => F (pick a)) := by
  unfold chooseMax
  apply le_antisymm
  · refine boolMax_le.mpr fun a => ?_
    split
    · next h =>
      have hh : a ∈ choices n d w E L pick :=
        mem_filter.mpr ⟨mem_univ _,(flagYes ..).mp h⟩
      exact Finset.le_sup (f:=fun x => F (pick x)) hh
    exact Nat.zero_le _
  refine Finset.sup_le fun a ha => ?_
  have h := (flagYes ..).mpr (mem_filter.mp ha).2
  apply le_trans _ (boolMax_le.mp le_rfl a)
  simp [h]

def coldLane (n : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :=
  chooseMax n d w 0 0 away fun f =>
    laneWord (coldGroups (upperProfile n d w 0 0 f)) 0 x y

def hotLane (n : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) (a : Bool) :=
  chooseMax n d w 0 0 near fun f =>
    let g := upperProfile n d w 0 0 f
    let q := laneWord (quietGroups g) 1 x y
    if a then q else laneWord (hotGroups g) 1 x y - q

theorem coldEq (n : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    coldLane n d w x y = coldRows n d w 0 0 x y := by
  rw [coldLane,chooseEq];rfl

theorem hotEq (n : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    hotLane n d w x y false = hotRows n d w 0 0 x y := by
  rw [hotLane,chooseEq];rfl

theorem quietEq (n : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    hotLane n d w x y true = quietRows n d w 0 0 x y := by
  rw [hotLane,chooseEq];rfl

def pilotWindow : Window := ⟨6,3,2,1,2,2,2⟩
theorem pilotLanes :
    coldRows 17 0 pilotWindow 0 0 2 3 = 26950 ∧
    hotRows 17 0 pilotWindow 0 0 1 1 = 48 ∧
    quietRows 17 0 pilotWindow 0 0 1 1 = 64 := by
  rw [←coldEq,←hotEq,←quietEq]
  decide +kernel
#print axioms pilotLanes
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
