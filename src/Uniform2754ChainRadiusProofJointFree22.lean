import Uniform2754ChainRadiusProofJointNumeric22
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

theorem lowTickets22 :
    ∀ big : Bool, ∀ x h : Fin 2, h.val ≤ x.val →
      initialRows 22 0 14 ({0} : Mask) big x.val 0 h.val = 0 := by
  decide +kernel

theorem emptyGroup22 (lim : ℕ) (v : Mask) {D : ℕ} (hD : D ≤ 1) (j a : ℕ) :
    integerGroup 22 0 8 lim {0} v D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z : initialRows 22 0 (22-8) ({0} : Mask) B.high x 0 h = 0 :=
      lowTickets22 B.high ⟨x,by omega⟩ ⟨h,by omega⟩ (show h ≤ x by omega)
    simp [z,raiseTicket]
  rfl

theorem free22 (unit p D : ℕ) (hD : D ≤ 1) :
    directTable unit 22 0 {0} 8 8 0 p 0 true D 0 = 0 := by
  simp [directTable,directRow,dotDigit,emptyGroup22 _ _ hD]

#print axioms free22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
