import Uniform2754ChainRadiusProofJointMixedBatch22
import Uniform2754ChainRadiusProofJointMixedProof22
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
open _root_.RadiusMini.Trial _root_.RadiusMini.Mixed
set_option maxHeartbeats 6500000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem mixedCombine (B s p D y γ : ℕ) :
    _root_.RadiusMini.Mixed.combine B s p D y γ =
    ∑ m : Fin 16, _root_.RadiusMini.Mixed.build B s p D y γ m := by
  unfold _root_.RadiusMini.Mixed.combine jointNucleus
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,sum_mul,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [_root_.RadiusMini.Mixed.build,nucleus,_root_.RadiusMini.Trial.add,←listSums,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add]
  ring

theorem fusedToValid (s p D y γ w : ℕ) (hs : s ≤ 14) (hp : p+D+γ ≤ 8)
    (check : fusedValid s p D y γ w) :
    _root_.RadiusMini.Mixed.validate s p D y γ w := by
  let Q := fun m : Fin 16 => hotBasisPoly (22-s-8) D (8-γ-(p-0)-(D-0)) (γ-0-0)
    (laneTickets 22 8 s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (hotRank s p y m)
  have ev (m : Fin 16) (B : ℕ) :
      (Q m).eval B = _root_.RadiusMini.Mixed.build B s p D y γ m := by
    exact (hotBasisEval _ _ _ _ _ _ _).trans
      (mixedViaBasis s p D γ 0 0 y hs (by omega) (by omega) (by omega) (by omega) m B)
  have ph (B : ℕ) :
      (∑ m : Fin 16,Q m).eval B = _root_.RadiusMini.Mixed.combine B s p D y γ := by
    rw [eval_finsetSum,mixedCombine]
    exact sum_congr rfl fun m _ => ev m B
  have fit : (∑ m : Fin 16,Q m).eval 1 < _root_.RadiusMini.Trial.base :=
    (ph 1).trans_lt check.1
  have single (m : Fin 16) : (Q m).eval 1 < _root_.RadiusMini.Trial.base := by
    rw [eval_finsetSum] at fit
    exact (single_le_sum (f:=fun m => (Q m).eval 1) (fun _ _ => Nat.zero_le _) (mem_univ m)).trans_lt fit
  constructor
  · intro m
    rw [←ev]
    exact single m
  have one (m : Fin 16) :
      _root_.RadiusMini.Mixed.quoteAt s p D y γ m = (Q m).coeff (22-(s+p)) *
        (2048^(3*22) * _root_.RadiusMini.Trial.mulDown D D) := by
    rw [_root_.RadiusMini.Mixed.quoteAt,←ev,←polynomial_limb _ _ (single m)]
    rfl
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [one,←sum_mul,←finsetSum_coeff,←polynomial_limb _ _ fit,ph]
  exact check.2
#print axioms fusedToValid
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
