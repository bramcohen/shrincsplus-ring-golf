import Uniform2754ChainRadiusProofJointBatchedAll22
import Uniform2754ChainRadiusProofJointHalf22
import Uniform2754ChainRadiusProofJointLift22
import Uniform2754ChainRadiusProofJointFactor22
import Uniform2754ChainRadiusProofJointLaneBasis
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
open _root_.RadiusMini.Trial _root_.Uniform2754.Small.Packed Polynomial
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 300000

theorem viaBasis (p D B : ℕ) (m : Fin 16) (hp : p ≤ 6) (hd : D ≤ 8-p) :
    basisPack 6 D (8-p-D) (fun a j => foldedC m p D j a) (mixedBase p m) B =
    built B p D m := by
  have e : 6+D+(8-p-D)=14-p := by omega
  simp only [basisPack,built,sumJet,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine congrArg (fun x : ℕ => x * (2048 * B + 1) ^ (8-p-D)) (congrArg₂ (· * ·) ?_ ?_)
  · refine sum_congr rfl fun a _ => ?_
    rw [halfReverse]
  refine sum_congr rfl fun j hj => ?_
  rw [mixedBaseEq _ _ _ hp (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem batchedEq (p D : ℕ) (m : Fin 16) (hp : p ≤ 6) (hd : D ≤ 8-p)
    (h : built 1 p D m < _root_.RadiusMini.Trial.base) :
    rowC p D m = batched p D m := by
  let g := fun a j => foldedC m p D j a
  let P := basisPoly 6 D (8-p-D) g (mixedBase p m)
  have ev (B : ℕ) : P.eval B = built B p D m :=
    (basisEval _ _ _ _ _ _).trans (viaBasis p D B m hp hd)
  have fit : P.eval 1 < _root_.RadiusMini.Trial.base := (ev _).trans_lt h
  have eq := polynomial_limb _ _ fit (14-p)
  rw [ev] at eq
  rw [batched,←show limb _root_.RadiusMini.Trial.base
      (built _root_.RadiusMini.Trial.base p D m) (14-p) =
      built _root_.RadiusMini.Trial.base p D m / _root_.RadiusMini.Trial.base^(14-p) %
        _root_.RadiusMini.Trial.base by rfl,eq]
  unfold P
  rw [show 14-p=6+D+(8-p-D) by omega,basisCoeff,sum_mul]
  simp only [rowC,_root_.RadiusMini.Trial.add,←listSums,downEq]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [liftedMix p D a j m (by omega) (by omega) (by omega)]
  unfold g
  ring

theorem packedPayment (p : ℕ) (hp : p ≤ 6) (D : ℕ) (hl : 2 ≤ D) (hd : D ≤ 8-p) :
    _root_.RadiusMini.Trial.ok p D := by
  obtain ⟨h,v⟩ := batchAll p hp D hl hd
  have eq : rowC p D = batched p D := funext fun m => batchedEq _ _ _ hp hd (h m)
  rw [reduced p D (by omega),eqC,okC,totalC,eq]
  exact v
#print axioms packedPayment
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
