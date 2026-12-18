import Uniform2754ChainRadiusProofFull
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000


def quote (j : ℕ) : ℕ := if j=0 then 993221953221416341907410248186450511 else 4424134729529040472047717103536793710878

def fee (j : ℕ) :=
  unitPair j (3-j) (1-j) (input 0 false [254,254] []) / 2 +
  unitPair j (3-j) (1-j) (input 0 true [254] [])

theorem tight (j : ℕ) (low : j ≤ 1) :
    (quote j:ℚ) - 1 < fee j * 2^158 ∧ fee j * 2^158 ≤ (quote j:ℚ) := by
  interval_cases j <;> decide +kernel

theorem billPair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
      factor c.blocks * fee c.active := by
  rw [compact_eq c com load,compact, factorPair c size,factorPair c size,dark,res,fee]
  ring

theorem pricePair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) (low : c.active ≤ 1)
    (weight : ℕ) (hw : factor c.blocks * 2^22 = (weight:ℚ)) :
    max 0 (PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0)) * 2^180 ≤
      ((weight * quote c.active:ℕ):ℚ) := by
  rw [billPair c com load size dark res,max_mul_of_nonneg _ _ (by positivity),zero_mul,Nat.cast_mul]
  apply max_le (by positivity)
  have h := mul_le_mul_of_nonneg_left (tight _ low).2 (Nat.cast_nonneg (α:=ℚ) weight)
  rw [←hw] at h
  rw [←hw]
  exact le_trans (by apply le_of_eq; ring) h

#print axioms pricePair
end PairMenu
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
