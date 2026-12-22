import Uniform2754IncompleteD1JumpDigits
import Uniform2754IncompleteD1JumpCache

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit weightedLaneSum)
open _root_.Uniform2754.D1.Fresh (foldNat foldNatSum)
set_option Elab.async false
set_option exponentiation.threshold 4096

def jumpWide (x : ℕ) :=
  foldNat (fun i => digit 192 i x * (2^576)^i) 29

theorem jumpWideDigit (x i : ℕ) :
    digit 576 i (jumpWide x) = if i < 29 then digit 192 i x else 0 := by
  rw [jumpWide,foldNatSum,weightedLaneSum]
  · simp only [jumpUnit 576 (by decide)]
    simp [mem_range]
  intro j
  simp only [jumpUnit 576 (by decide)]
  simp [mem_range]
  have h : digit 192 j x < 2^192 := Nat.mod_lt _ (by positivity)
  split <;> omega

def jumpPaidWord (table : ℕ → ℕ) (u q k : ℕ) :=
  foldNat (fun j => quietPaid u q k j * jumpWide (table (quietIndex k j))) (k+1)

def jumpRoom (u q k : ℕ) := foldNat (quietPaid u q k) (k+1) * 2^192 < 2^576

theorem jumpPaidDigit {table : ℕ → ℕ} (ok : jumpTest table 33 = true)
    {u q k : ℕ} (room : jumpRoom u q k) (hk : k ≤ 28) (i : ℕ) (hi : i ≤ 28) :
    digit 576 i (jumpPaidWord table u q k) =
      ∑ j ∈ range (k+1), quietPaid u q k j * jumpCoeff 2 j (quietBit 0 k 0 j) 0 0 i := by
  rw [jumpPaidWord,foldNatSum,weightedLaneSum]
  · apply sum_congr rfl
    intro j hj
    rw [jumpWideDigit,if_pos (Nat.lt_succ_of_le hi),
      jumpLookup ok k j i ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk) hi]
  intro l
  rw [jumpRoom,foldNatSum,sum_mul] at room
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro j _
  apply Nat.mul_le_mul_left
  rw [jumpWideDigit]
  split
  · exact Nat.le_of_lt (Nat.mod_lt _ (by positivity))
  exact Nat.zero_le _

#print axioms jumpWideDigit
#print axioms jumpPaidDigit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
