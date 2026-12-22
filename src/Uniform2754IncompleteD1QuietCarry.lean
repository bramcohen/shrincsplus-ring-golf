import Uniform2754IncompleteD1QuietCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietBitLt {b : ℕ} (hb : b < 16) (t k i : ℕ) : quietBit t k b i < 16 := by
  unfold quietBit
  split
  · exact Nat.or_lt_two_pow (n:=4) hb (Nat.pow_lt_pow_right (by decide) (by omega))
  exact hb

structure QuietCarry (k b x n : ℕ) (xs : List ℕ) : Prop where
  code : QuietCode xs x n
  small : b < 16
  room : (n = 0 ∧ b = 0) ∨ n+k ≤ 3

theorem quietStart (k i : ℕ) : QuietCarry i (quietBit 0 k 0 i) 0 0 [] := by
  refine ⟨quietEmpty,quietBitLt (by decide) _ _ _,?_⟩
  unfold quietBit
  split <;> omega

variable {k b x n : ℕ} {xs : List ℕ}

theorem QuietCarry.next (h : QuietCarry k b x n xs) (t : ℕ) {i : ℕ} (hi : i ≤ k) :
    QuietCarry i (quietBit t k b i) (extendCode x n b (k-i)) (nextLen n b (k-i))
      (quietRest k b i xs).mergeSort := by
  have step := h.code.extend h.small (k-i)
  refine ⟨?_,quietBitLt h.small _ _ _,?_⟩
  · obtain ⟨ys,perm,enc,len,good⟩ := step.witness
    exact ⟨ys,(List.mergeSort_perm _ _).trans perm,enc,len,good⟩
  have room := h.room
  unfold nextLen quietBit
  split <;> split <;> omega

theorem QuietCarry.finish (h : QuietCarry k b x n xs) (t : ℕ) :
    (quietActive k (quietBit t k b k) ++ xs).Perm
      (decodeMasks 7 (extendCode x n (quietBit t k b k) k)) := by
  apply (h.code.extend (quietBitLt h.small t k k) k).decode
  have room := h.room
  unfold nextLen quietBit
  split_ifs <;> omega

#print axioms quietStart
#print axioms QuietCarry.next
#print axioms QuietCarry.finish
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
