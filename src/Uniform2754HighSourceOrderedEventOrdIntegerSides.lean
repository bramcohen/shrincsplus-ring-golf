import Uniform2754HighSourceOrderedEventOrdPackBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers

structure Sides (D : ℕ) where
  plus : ℕ
  minus : ℕ
  disjoint : plus = 0 ∨ minus = 0

namespace Sides
variable {D : ℕ} (s : Sides D)

def value := ((s.plus:ℚ) - s.minus) / D

def upper (x : ℕ) := (x+1)*s.plus
def lower (x : ℕ) := x*s.minus

theorem envelope (x t : ℕ) :
    Raw.envelope x t s.value =
      ((s.upper x : ℚ) - s.lower x) / (t * (D:ℚ)) := by
  have h : (x:ℚ)/t ≤ ((x:ℚ)+1)/t := div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold Raw.envelope
  rcases s.disjoint with he|he
  · have hs : s.value ≤ 0 := by
      unfold value
      rw [he,Nat.cast_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by positivity)) (by positivity)
    rw [max_eq_left (mul_le_mul_of_nonpos_right h hs)]
    simp only [value,upper,lower,he,Nat.cast_zero,Nat.cast_mul,mul_zero,zero_sub,
      div_mul_div_comm,mul_neg]
  have hs : 0 ≤ s.value := by simp only [value,he,Nat.cast_zero,sub_zero]; positivity
  rw [max_eq_right (mul_le_mul_of_nonneg_right h hs)]
  simp only [value,upper,lower,he,Nat.cast_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_zero,sub_zero,div_mul_div_comm]

#print axioms envelope
end Sides
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
