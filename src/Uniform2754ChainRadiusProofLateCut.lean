import Uniform2754ChainRadiusProofLateSkip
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

def top (i : Fin 4) := if i.val < 2 then 510 else 508
def mid (i : Fin 4) := if i.val < 2 then 254 else 252
def low (i : Fin 4) := if i.val < 2 then 126 else 124
def due (q : ℕ) (i : Fin 4) (z : ℕ) := floorDue q (Ordinary2754.cap q) i z
def f (q : ℕ) (i : Fin 4) := rule q (8+i.val)

def Check (q : ℕ) (i : Fin 4) (k : ℕ) :=
  mid i < k ∧ k ≤ 2*mid i ∧ k ≤ top i ∧
  opcode q (8+i.val) (top i) k = 2 ∧ opcode q (8+i.val) (mid i) k = 2 ∧
  empty (levelsAt i) (f q i) 519 (low i) k 2 = true ∧
  empty (levelsAt i) (f q i) 519 (low i) (k-mid i) 1 = true

theorem cut3 (i : Fin 4) (z : ℕ) (hz : z=1 ∨ z=3) : Check 3 i (due 3 i z) := by
  rcases hz with rfl|rfl <;> fin_cases i <;> unfold Check <;> decide +kernel

theorem steps (i : Fin 4) :
    Draws.ceiling (J i) (C i) = top i ∧
    belowHeight (J i) (C i) (top i) = mid i ∧
    belowHeight (J i) (C i) (mid i) = low i := by
  unfold Draws.ceiling belowHeight
  rw [menuHeights]
  fin_cases i <;> decide +kernel

#print axioms cut3

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
