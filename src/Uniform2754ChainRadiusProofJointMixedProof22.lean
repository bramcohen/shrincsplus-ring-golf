import Uniform2754ChainRadiusProofJointMixedMini22
import Uniform2754ChainRadiusProofJointMaster22
import Uniform2754ChainRadiusProofJointLaneRank
import Uniform2754ChainRadiusProofJointAllPrices22
import Uniform2754ChainRadiusProofJointStays22
import Uniform2754ChainRadiusProofJointExpandedTicket22
import Uniform2754ChainRadiusProofJointHotLift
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
section
section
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
theorem mixedSeedEq (s p y : ℕ) (m : Fin 16) (j : ℕ) (hs : s+p ≤ 22) (hj : j ≤ 22-(s+p)) :
    hotRank s p y m j = _root_.RadiusMini.Mixed.seed s p y m j := by
  rw [hotRank,_root_.RadiusMini.Mixed.seed,_root_.RadiusMini.Trial.add,←listSums]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split
  · rename_i h
    rw [whenHigh h]
    rfl
  rw [sameSleep (by omega) (by omega)]


theorem mixedViaBasis (s p D A t k y : ℕ) (hs : s ≤ 14) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ 8) (m : Fin 16) (B : ℕ) :
    hotPacked 22 8 s p D A t k y 0 {0} m B =
    _root_.RadiusMini.Mixed.build B s p D y (A-t-k) m := by
  have ex : 22-s-8 = 14-s := by omega
  have ex2 : 8-A-(p-t)-(D-k)=8-p-D-(A-t-k) := by omega
  have e : 14-s+D+(8-p-D-(A-t-k))+(A-t-k)=22-(s+p) := by omega
  simp only [hotPacked,hotBasisPack,_root_.RadiusMini.Mixed.build,_root_.RadiusMini.Mixed.strip,ex,ex2,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine congrArg (fun x : ℕ => x * (2048*B+1)^(8-p-D-(A-t-k))) (congrArg₂ (· * ·) ?_ ?_)
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    change _ * reverseTable (D+a) (fun j => integerGroup 22 0 8 (laneLimit 22 (s+p)) {0} (Bands.Cohorts.ChainRim.masked m) D j a) B * _ = _
    rw [expandedReverse _ _ _ _ _ (by omega) (by omega)]
  refine sum_congr rfl fun j hj => ?_
  rw [mixedSeedEq _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem mixedAt22 (s p D A t k w : ℕ) (bit : Bool) (hs : s ≤ 14) (ht : t ≤ p) (hk : k ≤ D)
    (hhot : t+k ≤ A) (hcold : A+(p-t)+(D-k) ≤ 8)
    (check : _root_.RadiusMini.Mixed.validate s p D (if bit then t else t-1) (A-t-k) w) :
    directTable (2^500) 22 0 {0} s 8 A p t bit D k * 2^320 ≤ w * common (2^500) 22 := by
  have eq := mixedViaBasis s p D A t k (if bit then t else t-1) hs ht hk hhot hcold
  have aux := check.2
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at aux
  have fit (m : Fin 16) :
      hotPacked 22 8 s p D A t k (if bit then t else t-1) 0 {0} m 1 < _root_.RadiusMini.Trial.base :=
    (eq m 1).trans_lt (check.1 m)
  refine (Nat.mul_le_mul_right _ (hotTable (by omega) ht hk hhot hcold (by omega) 0 {0} bit _ fit)).trans ?_
  refine le_trans (Nat.mul_le_mul_right _ (sum_le_sum fun m _ => ?_)) aux
  rw [eq,_root_.RadiusMini.Mixed.quoteAt,downEq,Nat.descFactorial_self,mul_comm]
  exact le_rfl

theorem mixedPilot22 :
    directTable (2^500) 22 0 {0} 3 8 2 1 1 true 2 0 * 2^320 ≤
      _root_.RadiusMini.Mixed.sample * common (2^500) 22 :=
  mixedAt22 _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) _root_.RadiusMini.Mixed.sample_ok
#print axioms mixedPilot22
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
