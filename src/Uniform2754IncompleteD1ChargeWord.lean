import Uniform2754IncompleteD1JumpDigits
import Uniform2754IncompleteD1ClassFold

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (weightedLaneSum)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily (jumpUnit)

def chargeSlot (z : ℕ × ℕ) := 4*z.1 + z.2

def chargeWord (n : ℕ) (amount : ℕ → ℕ) (label : ℕ → ℕ × ℕ) (base : ℕ) :=
  foldNat (fun i => if amount i = 0 then 0 else amount i * base^(chargeSlot (label i))) n

theorem chargeWordSum (n : ℕ) (amount : ℕ → ℕ) (label : ℕ → ℕ × ℕ) (base : ℕ) :
    chargeWord n amount label base =
      ∑ i ∈ range n, amount i * base^(chargeSlot (label i)) := by
  rw [chargeWord,foldNatSum]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h
    rw [h,zero_mul]
  rfl

theorem chargeDigit {n w : ℕ} {amount : ℕ → ℕ} {label : ℕ → ℕ × ℕ}
    (pos : 0 < w) (room : chargeWord n amount label 1 < 2^w)
    (small : ∀ i < n, amount i ≠ 0 → (label i).2 < 4) {z : ℕ × ℕ} (hz : z.2 < 4) :
    digit w (chargeSlot z) (chargeWord n amount label (2^w)) =
      ∑ i ∈ range n, if label i = z then amount i else 0 := by
  rw [chargeWordSum] at room ⊢
  simp only [one_pow,mul_one] at room
  rw [weightedLaneSum]
  · apply sum_congr rfl
    intro i hi
    rw [jumpUnit w pos]
    by_cases h : amount i = 0
    · simp [h]
    have ht := small i (mem_range.mp hi) h
    have he : chargeSlot z = chargeSlot (label i) ↔ label i = z := by
      rw [Prod.ext_iff]
      unfold chargeSlot
      omega
    simp [he]
  intro j
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro i _
  rw [jumpUnit w pos]
  split <;> simp

#print axioms chargeDigit
end Uniform2754.D1.Fresh
