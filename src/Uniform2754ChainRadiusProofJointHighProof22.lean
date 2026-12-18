import Uniform2754ChainRadiusProofJointMixedProof22
import Uniform2754ChainRadiusProofJointHighSample22
import Uniform2754ChainRadiusProofJointHighBody22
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
open _root_.Uniform2754.Small.Packed Polynomial
open _root_.RadiusMini.Trial _root_.RadiusMini.High
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
set_option maxHeartbeats 6500000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem wholeReverse (B b p D a : ℕ) (m : Fin 16) (ha : D+a ≤ 22) :
    reverseTable (D+a) (fun j => integerGroup 22 0 b (laneLimit 22 p) {0}
      (Bands.Cohorts.ChainRim.masked m) D j a) B =
      _root_.RadiusMini.High.smart B p D a m := by
  unfold _root_.RadiusMini.High.smart
  split
  · exact freeReverse B b p D a m (by omega) ha
  simp_rw [anyCount 22 b 8,entireTicket m p D _ a (by omega) ha]
  simp only [reverseTable,entirePlan,_root_.RadiusMini.High.kernel,_root_.RadiusMini.High.reverse,
    _root_.RadiusMini.Trial.add,←listSums,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  let e := D-x+a+r
  let f := fun i => _root_.RadiusMini.High.leftCost D a x h r *
    _root_.RadiusMini.High.finalRow m p x e a i
  refine (zipper B (D+a) e (h-r) f (by unfold e;omega)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have eq : D+a-(k+(h-r))=x-h+(e-k) := by unfold e;omega
  rw [eq,pow_add]
  unfold f e
  ring

theorem globalCombine (B b s p D A t k y : ℕ) (hs : s+b ≤ 22)
    (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b) :
    _root_.RadiusMini.High.together B b s p D y (A-t-k) =
    ∑ m : Fin 16, hotPacked 22 b s p D A t k y 0 {0} m B := by
  unfold _root_.RadiusMini.High.together _root_.RadiusMini.High.root
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,sum_mul,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  have ex : b-A-(p-t)-(D-k) = b-p-D-(A-t-k) := by omega
  have e : 22-s-b+D+(b-p-D-(A-t-k))+(A-t-k)=22-(s+p) := by omega
  simp only [hotPacked,hotBasisPack,_root_.RadiusMini.High.row,_root_.RadiusMini.Mixed.strip,
    ex,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  rw [mul_right_comm _ _ ((2048*B+8)^(A-t-k))]
  refine congrArg (fun x : ℕ => x * (2048*B+1)^(b-p-D-(A-t-k))) (congrArg₂ (· * ·) ?_ ?_)
  · rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    change _ = _ * reverseTable (D+a) (fun j => integerGroup 22 0 b
      (laneLimit 22 (s+p)) {0} (Bands.Cohorts.ChainRim.masked m) D j a) B * _
    rw [wholeReverse _ _ _ _ _ _ (by omega),pow_add]
    ring
  refine sum_congr rfl fun j hj => ?_
  rw [mixedSeedEq _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem globalAt (b s p D A t k w : ℕ) (bit : Bool) (hs : s+b ≤ 22)
    (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b)
    (check : _root_.RadiusMini.High.verified b s p D (if bit then t else t-1) (A-t-k) w) :
    directTable (2^500) 22 0 {0} s b A p t bit D k * 2^320 ≤ w * common (2^500) 22 := by
  let y := if bit then t else t-1
  let Q := fun m : Fin 16 => hotBasisPoly (22-s-b) D (b-A-(p-t)-(D-k)) (A-t-k)
    (laneTickets 22 b s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (hotRank s p y m)
  have ev (m : Fin 16) (B : ℕ) : (Q m).eval B = hotPacked 22 b s p D A t k y 0 {0} m B :=
    hotBasisEval _ _ _ _ _ _ _
  have ph (B : ℕ) : (∑ m : Fin 16,Q m).eval B =
      _root_.RadiusMini.High.together B b s p D y (A-t-k) := by
    rw [eval_finsetSum,globalCombine B b s p D A t k y hs ht hk hot cold]
    exact sum_congr rfl fun m _ => ev m B
  have fit : (∑ m : Fin 16,Q m).eval 1 < _root_.RadiusMini.Trial.base :=
    (ph 1).trans_lt check.1
  have single (m : Fin 16) : (Q m).eval 1 < _root_.RadiusMini.Trial.base := by
    rw [eval_finsetSum] at fit
    exact (single_le_sum (f:=fun m => (Q m).eval 1) (fun _ _ => Nat.zero_le _) (mem_univ m)).trans_lt fit
  have ready (m : Fin 16) : hotPacked 22 b s p D A t k y 0 {0} m 1 < _root_.RadiusMini.Trial.base :=
    (ev m 1).symm.trans_lt (single m)
  refine (Nat.mul_le_mul_right _ (hotTable hs ht hk hot cold (by decide) 0 {0} bit _ ready)).trans ?_
  have hy : (if bit then t else t-1) = y := rfl
  simp only [hy,←ev,polynomial_limb _ _ (single _),←mul_sum,←finsetSum_coeff,
    ←polynomial_limb _ _ fit,ph]
  rw [mul_comm (2048^(3*22)*D.factorial),←Nat.descFactorial_self,←downEq]
  exact check.2
theorem globalPilot : directTable (2^500) 22 0 {0} 6 16 2 1 1 true 13 0 * 2^320 ≤
      _root_.RadiusMini.High.sampleHigh * common (2^500) 22 :=
  globalAt 16 6 1 13 2 1 0 _ true (by decide) (by decide) (by decide) (by decide)
    (by decide) _root_.RadiusMini.High.high_ok
#print axioms globalPilot
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
