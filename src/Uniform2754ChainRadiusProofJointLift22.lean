import Uniform2754ChainRadiusProofJointBatched22
import Uniform2754ChainRadiusProofJointLaneLift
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
open _root_.RadiusMini.Trial
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option exponentiation.threshold 300000
set_option maxHeartbeats 5000000

def lump (p : ℕ) (m : Fin 16) (u : ℕ) :=
  WarmCore.amount (WarmCore.Pilot.val p) (m.val*(8+p+1)+u) * 2048^u

def mixedBase (p : ℕ) (m : Fin 16) (j : ℕ) :=
  ∑ u ∈ range (8+p+1), lump p m u * sleepy (bare u) (8+p-u) (8+p-u) j

theorem mixedBaseEq (p : ℕ) (m : Fin 16) (j : ℕ) (hp : p ≤ 6) (hj : j ≤ 14-p) :
    mixedBase p m j = baseMix p m j := by
  rw [mixedBase,baseMix,_root_.RadiusMini.Trial.add,←listSums]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split
  · rename_i h
    rw [whenHigh h];rfl
  rw [sameSleep (by omega) (by omega)]
  rfl

theorem liftedMix (p D a j : ℕ) (m : Fin 16) (hp : p+D ≤ 8) (ha : a ≤ 6) (hj : j ≤ D+a) :
    mixF m p D a j =
      2048^66 * liftRow 8 (liftRow 1 (mixedBase p m) (8-p-D)) (6-a) j := by
  have h1 : liftRow 1 (mixedBase p m) (8-p-D) =
      fun j => ∑ u ∈ range (8+p+1),
        liftRow 1 (fun i => lump p m u * sleepy (bare u) (8+p-u) (8+p-u) i) (8-p-D) j := by
    funext i
    exact liftSum _ _ _ _ _
  rw [mixF,_root_.RadiusMini.Trial.add,←listSums,h1,liftSum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have pull (a : ℕ) (f : ℕ → ℕ) : liftRow 1 (fun i => a * f i) (8-p-D) =
      fun i => a * liftRow 1 f (8-p-D) i := by funext i;exact liftMul ..
  have eq : _root_.RadiusMini.Trial.price p D u a j =
      sleepy (bare u) (22-u-(D+a)) (14+p-u-a) j := by
    rw [_root_.RadiusMini.Trial.price]
    split
    · rename_i h;rw [whenHigh h];rfl
    exact (sameSleep (by omega) (by omega) _).symm
  rw [eq,pull _ (fun i => sleepy (bare u) (8+p-u) (8+p-u) i),
    liftMul _ _ _ (6-a) j,←overEight,
    show 8+p-u+(8-p-D)+(6-a)=22-u-(D+a) by omega,show 8+p-u+(6-a)=14+p-u-a by omega]
  unfold lump
  rw [pow_add]
  ring
#print axioms liftedMix
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
