import Uniform2754ChainRadiusProofJointTicket22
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
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.Trial
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 320000

theorem maskBack : ∀ m : Fin 16, maskSlot (Bands.Cohorts.ChainRim.masked m) = m := by
  decide +kernel

def slotEquiv : Fin 16 ≃ Mask :=
  ⟨Bands.Cohorts.ChainRim.masked,maskSlot,maskBack,maskSlot_ok⟩

theorem totalEq22 (p D : ℕ) (hp : p ≤ 6) (hd : D ≤ 8-p) :
    gridFee compressedRank22 p D = _root_.RadiusMini.Trial.total p D := by
  have h : p+D ≤ 8 := by omega
  have ex : ∀ u, (neutral 22 0 8 0 8 0 p 0 u).ctx.extra = 6 := by
    intro u;change 22-8-p-(8-p)=6;omega
  unfold gridFee _root_.RadiusMini.Trial.total
  rw [←Equiv.sum_comp slotEquiv,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  refine sum_congr rfl fun m _ => ?_
  simp only [show slotEquiv m = Bands.Cohorts.ChainRim.masked m by rfl,maskBack,
    directRow,ex,_root_.RadiusMini.Trial.row,_root_.RadiusMini.Trial.mix,
    _root_.RadiusMini.Trial.add,←listSums,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+a+1 ≤ 22+1 by omega)) ?_).symm ?_
  · intro j _ hj
    rw [mem_range] at hj
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [digitEq22 _ _ _ _ _ _ (by omega) h (by omega),cheapDigit,
      narrowGroup _ _ _ _ _ _ _ _ _ (by omega),zero_mul,zero_mul,zero_mul,mul_zero]
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu hj
  rw [digitEq22 _ _ _ _ _ _ (by omega) h (by omega),cheapDigit,
    workEq22 _ _ _ _ _ hp (by omega) (by omega),ticketEq _ _ _ _ _ (by omega) (by omega),
    samePrice _ (by omega) h (by omega) (by omega),downEq,downEq,Nat.descFactorial_self]
  unfold compressedRank22
  ring

theorem fromPayments (paid : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → _root_.RadiusMini.Trial.ok p D) :
    Invoice22 := by
  intro p hp D hlo hd
  rw [totalEq22 p D hp hd]
  exact paid p hp D hlo hd

#print axioms fromPayments
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
