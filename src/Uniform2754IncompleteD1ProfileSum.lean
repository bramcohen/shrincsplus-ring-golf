import Uniform2754IncompleteD1ProfileWord
import Uniform2754IncompleteD1LaneSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open _root_.Uniform2754.SideEval.Wide (digit weightedLaneSum)
open Layout

def profileSum {α : Type} (s : Finset α) (cost : α → ℕ) (v : α → RateCounts) (w : ℕ) :=
  ∑ j ∈ s, cost j * profileWord w (v j)

theorem sumEncoded {α : Type} (s : Finset α) (cost : α → ℕ) (v : α → RateCounts)
    (q w : ℕ) (size : ∀ j ∈ s, countSize (v j) ≤ q)
    (room : (1 + ∑ j ∈ s, cost j) * 9^q < 2^w) (d : ℕ) :
    ∑ j ∈ s, (cost j : ℚ) * (v j).vector d =
      (d.factorial : ℚ) * digit w d (profileSum s cost v w) := by
  rw [add_mul,one_mul] at room
  have enc (j : α) (hj : j ∈ s) :=
    profileEncoded w (v j) ((Nat.pow_le_pow_right (by decide : 0 < 9) (size j hj)).trans_lt
      ((Nat.le_add_right _ _).trans_lt room))
  have lim (i : ℕ) : ∑ j ∈ s, cost j * digit w i (profileWord w (v j)) < 2^w := by
    apply lt_of_le_of_lt _ ((Nat.le_add_left _ _).trans_lt room)
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    exact Nat.mul_le_mul_left _ (((enc j hj).size i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 9) (size j hj)))
  rw [profileSum,weightedLaneSum s cost _ w lim,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [(enc j hj).value,Nat.cast_mul,mul_left_comm]

#print axioms sumEncoded
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
