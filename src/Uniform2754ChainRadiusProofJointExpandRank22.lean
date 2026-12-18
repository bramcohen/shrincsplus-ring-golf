import Uniform2754ChainRadiusProofJointMaster22
import Uniform2754ChainRadiusProofJointLaneRank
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
namespace Long
open _root_.RadiusMini.Extended _root_.RadiusMini.Trial
set_option maxHeartbeats 7000000
set_option maxRecDepth 46000
set_option exponentiation.threshold 1500000

theorem seedEq (s p : ℕ) (m : Fin 16) (j : ℕ) (hs : s+p ≤ 22) (hj : j ≤ 22-(s+p)) :
    packedRank s p m j = _root_.RadiusMini.Extended.seed s p m j := by
  rw [packedRank,_root_.RadiusMini.Extended.seed,_root_.RadiusMini.Trial.add,←listSums]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split
  · rename_i h
    rw [whenHigh h]
    rfl
  rw [sameSleep (by omega) (by omega)]

theorem rowExpand22 (s p D : ℕ) (m : Fin 16) (hs : s ≤ 14) (hp : p+D ≤ 8)
    (eq : ∀ B, basisPack (22-s-8) D (8-p-D)
      (laneTickets 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (packedRank s p m) B =
      _root_.RadiusMini.Extended.build B s p D m)
    (fit : _root_.RadiusMini.Extended.build 1 s p D m < _root_.RadiusMini.Trial.base) :
    rowCore 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m) (2^500) ≤
      _root_.RadiusMini.Extended.quoteAt s p D m := by
  rw [←eq] at fit
  refine (rowUpper (by omega) hp (by decide) _ _ _ _ fit).trans ?_
  rw [eq,_root_.RadiusMini.Extended.quoteAt,downEq,Nat.descFactorial_self,mul_comm]
  exact le_rfl

theorem scope22 (s p D w : ℕ) (hs : s ≤ 14) (hp : p+D ≤ 8)
    (eq : ∀ m : Fin 16, ∀ B, basisPack (22-s-8) D (8-p-D)
      (laneTickets 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (packedRank s p m) B =
      _root_.RadiusMini.Extended.build B s p D m)
    (ct : _root_.RadiusMini.Extended.validate s p D w) :
    directTable (2^500) 22 0 {0} s 8 0 p 0 true D 0 * 2^320 ≤ w * common (2^500) 22 := by
  have aux := ct.2
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at aux
  rw [collapseCore (by omega) hp,←Equiv.sum_comp slotEquiv]
  exact (Nat.mul_le_mul_right _ (sum_le_sum fun m _ =>
    rowExpand22 s p D m hs hp (eq m) (ct.1 m))).trans aux
#print axioms scope22
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
