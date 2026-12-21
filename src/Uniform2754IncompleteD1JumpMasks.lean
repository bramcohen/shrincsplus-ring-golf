import Uniform2754IncompleteD1JumpState
import Uniform2754IncompleteD1QuietCarry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem jumpMaskJoin {i k : ℕ} (hi : i ≤ k) (b : ℕ) (xs : List ℕ) :
    quietActive i (quietBit 3 k b i) ++ quietRest k b i xs =
      quietActive k (quietBit 3 k b i) ++ xs := by
  by_cases eq : i = k
  · subst i
    simp [quietRest,quietActive]
  have e : quietBit 3 k b i = b := by simp [quietBit,eq]
  rw [e,quietRest,←List.append_assoc]
  by_cases hb : b = 0
  · simp [quietActive,hb]
  simp only [quietActive,if_neg hb,←List.replicate_add,Nat.add_sub_of_le hi]

theorem jumpMasks (r : Row) (c : ℕ) {k b x n i : ℕ} {xs : List ℕ}
    (carry : QuietCarry k b x n xs) (hk : 0 < k) (hi : i ≤ k) :
    let s := jumpState r c k b xs
    let m := updated 3 s (quietMarks s (quietSplit s b i)) (quietIdle k i)
    (m.active ++ m.retired).Perm
      (decodeMasks 7 (extendCode x n (quietBit 3 k b i) k)) := by
  dsimp only
  rw [jumpUpdate r 3 c k b i xs hk]
  dsimp only
  rw [jumpMaskJoin hi]
  by_cases eq : i = k
  · subst i
    exact carry.finish 3
  rw [show quietBit 3 k b i = b by simp [quietBit,eq]]
  apply (carry.code.extend carry.small k).decode
  have h := carry.room
  unfold nextLen
  split <;> omega

#print axioms jumpMasks
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
