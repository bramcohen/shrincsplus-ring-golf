import Uniform2754ChainRadiusProofJointExpandRank22
import Uniform2754ChainRadiusProofJointAllPrices22
import Uniform2754ChainRadiusProofJointStays22
import Uniform2754ChainRadiusProofJointExpandedTicket22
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
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
set_option exponentiation.threshold 1500000
set_option maxHeartbeats 6000000
set_option maxRecDepth 44000
theorem allViaBasis (s p D : ℕ) (hs : s ≤ 14) (hp : p+D ≤ 8) (m : Fin 16) (B : ℕ) :
    basisPack (22-s-8) D (8-p-D) (laneTickets 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (packedRank s p m) B =
    _root_.RadiusMini.Extended.build B s p D m := by
  have ex : 22-s-8 = 14-s := by omega
  have e : 14-s+D+(8-p-D)=22-(s+p) := by omega
  simp only [basisPack,_root_.RadiusMini.Extended.build,_root_.RadiusMini.Extended.strip,ex,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine congrArg (fun x : ℕ => x * (2048*B+1)^(8-p-D)) (congrArg₂ (· * ·) ?_ ?_)
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    change _ * reverseTable (D+a) (fun j => integerGroup 22 0 8 (laneLimit 22 (s+p)) {0} (Bands.Cohorts.ChainRim.masked m) D j a) B * _ = _
    rw [expandedReverse _ _ _ _ _ (by omega) (by omega)]
  refine sum_congr rfl fun j hj => ?_
  rw [seedEq _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]
theorem forecastAt22 (s : ℕ) (hs : s ≤ 14)
    (tested : ∀ p : ℕ,p ≤ 6 → _root_.RadiusMini.Extended.testRow s p) :
    Forecast22 _root_.RadiusMini.Extended.prices s := by
  constructor
  · rw [listSums]
    exact _root_.RadiusMini.Extended.guard ⟨s,by omega⟩
  intro p hp D lo hi
  have h := tested p hp ⟨D-2,by omega⟩ (by dsimp;omega)
  dsimp only at h
  rw [Nat.sub_add_cancel lo] at h
  exact scope22 s p D _ hs (by omega) (allViaBasis s p D hs (by omega)) h
#print axioms forecastAt22
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
