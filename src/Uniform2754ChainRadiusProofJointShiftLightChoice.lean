import Uniform2754ChainRadiusProofJointShiftLightContract
import Uniform2754ChainRadiusProofJointShiftFused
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
