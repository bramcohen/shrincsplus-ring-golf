import Uniform2754ChainRadiusProofJointBatched22
import Uniform2754ChainRadiusProofJointReverse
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
set_option exponentiation.threshold 300000
set_option maxHeartbeats 4300000

theorem zipper (B N e z : ℕ) (f : ℕ → ℕ) (hz : e+z ≤ N) :
    (∑ j ∈ range (N+1), (if z ≤ j ∧ j-z ≤ e then f (j-z) else 0) * B^(N-j)) =
      ∑ k ∈ range (e+1), f k * B^(N-(k+z)) := by
  simp only [ite_mul,zero_mul,←sum_filter]
  refine sum_bij (fun j _ => j-z) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  · intro i hi j hj eq
    simp only [mem_filter,mem_range] at hi hj
    omega
  · intro k hk
    simp only [mem_range] at hk
    exact ⟨k+z,by simp only [mem_filter,mem_range];omega,by omega⟩
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    rw [Nat.sub_add_cancel hj.2.1]

theorem halfReverse (B p D a : ℕ) (m : Fin 16) :
    reverseTable (D+a) (fun j => foldedC m p D j a) B =
      _root_.RadiusMini.Trial.half B p D a m := by
  simp only [reverseTable,foldedC,_root_.RadiusMini.Trial.half,revFront,revBack,
    _root_.RadiusMini.Trial.add,←listSums,viaEq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_range] at hz
  let e := D-y+a
  let f := fun i => frontSum D y z * backC m p e a i * (2^42)^(44-(D+e))
  refine (zipper B (D+a) e z f (by unfold e;omega)).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have eq : D+a-(k+z)=y-z+(e-k) := by unfold e;omega
  rw [eq,pow_add]
  unfold f e
  ring
#print axioms halfReverse
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
