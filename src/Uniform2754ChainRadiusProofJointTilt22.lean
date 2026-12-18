import Uniform2754ChainRadiusProofJointNeck22Sum
import Uniform2754ChainRadiusProofJointTransform22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty MenuDP

def slotPosition (m : Mask) : Fin 8 :=
  ⟨(if (1:Fin 4) ∈ m then 1 else 0) + (if (2:Fin 4) ∈ m then 2 else 0) +
    (if (3:Fin 4) ∈ m then 4 else 0),by split_ifs <;> decide⟩

def multiplier (m : Mask) := WarmMini.Neck22.scale (slotPosition m)

theorem placeSlot : ∀ m : Mask, earlySlots m 0 [0,1,2,3] =
    WarmMini.Neck22.positions (slotPosition m) := by decide +kernel

theorem noDue22 : ∀ m : Mask, Partial.due false 0 m = ∅ := by decide +kernel

theorem eligible22 : ∀ m : Mask, m ∈ Paired.Duty.selected 0 false false →
    m ∈ Bands.first 0 := by decide +kernel

def replace22 (F : Stack) (x : ℚ) : Stack := fun m t s =>
  if s=8 then multiplier m * x else F m t s

def scaledCharge22 (k : ℕ) (n : Bool → ℕ) (v : Bool) (m : Mask) :=
  if 8 ≤ populationSize k n then
    (unitCoeff 16 7 k n ∅ v m 8 : ℚ) * multiplier m / commonUnit 7 k n
  else 0

theorem scaledPart22 (k : ℕ) (n : Bool → ℕ) (v : Bool) (m : Mask) (F : Stack) (z : ℚ) (a : ℕ) :
    Paired.ticketPrice 16 7 k n ∅ v m (replace22 F z m a) =
    Paired.ticketPrice 16 7 k n ∅ v m (replace22 F 0 m a) + scaledCharge22 k n v m * z := by
  rw [Paired.unitEq,Paired.unitEq]
  let N := populationSize k n
  let r (s : ℕ) := (unitCoeff 16 7 k n ∅ v m s : ℚ)
  have eq (s : ℕ) : r s * replace22 F z m a s =
      r s * replace22 F 0 m a s + if s=8 then r 8*(multiplier m*z) else 0 := by
    by_cases h : s=8 <;> simp [replace22,h]
  change (∑ s ∈ range (N+1),r s * replace22 F z m a s)/_ =
    (∑ s ∈ range (N+1),r s * replace22 F 0 m a s)/_ + _
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_range,Nat.lt_succ_iff,add_div]
  unfold scaledCharge22 r N
  split <;> ring

def scaledFactor22 (k : ℕ) (n : Bool → ℕ) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,
    (scaledCharge22 k n true m + scaledCharge22 k n false m)/2

theorem splitScaled22 (k : ℕ) (n : Bool → ℕ) (F : Stack) (z : ℚ) :
    billEnd 16 k n 0 false false (replace22 F z) =
    billEnd 16 k n 0 false false (replace22 F 0) + scaledFactor22 k n * z := by
  unfold billEnd scaledFactor22
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [noDue22]
  simp only [endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,scaledPart22 k n _ m F z]
  ring

def markedPrice22 (k : ℕ) (n : Bool → ℕ) (v : Bool) :=
  ∑ m ∈ Paired.Duty.selected 0 false false, unitCoeff 16 7 k n ∅ v m 8 * multiplier m

theorem exactScaled22 (k : ℕ) (n : Bool → ℕ) (h : populationSize k n = 14) :
    scaledFactor22 k n =
      ((markedPrice22 k n true : ℚ)+markedPrice22 k n false)/(2*23120^15) := by
  have d : commonUnit 7 k n = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  have lo : 8 ≤ populationSize k n := by rw [h]; decide
  unfold scaledFactor22 markedPrice22
  simp only [scaledCharge22,if_pos lo,d,Nat.cast_sum,Nat.cast_mul,←sum_div,sum_add_distrib]
  ring
#print axioms exactScaled22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
