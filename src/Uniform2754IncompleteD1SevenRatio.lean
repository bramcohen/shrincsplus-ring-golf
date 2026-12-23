import Uniform2754IncompleteD1YoungEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option exponentiation.threshold 512

theorem sevenRatio {q b : ℕ} (c : ℕ) (hb : b ≤ q) :
    drawFactor q c b / ((q-c).factorial : ℚ) =
      if c ≤ b then 1 / ((q-b).factorial : ℚ) else 0 := by
  unfold drawFactor
  split
  · rename_i le
    have fac := Nat.factorial_mul_descFactorial (by omega : b-c ≤ q-c)
    rw [show q-c-(b-c) = q-b by omega] at fac
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm,
      ←Nat.cast_mul,fac]
  simp

theorem sevenScale {q b : ℕ} (c h x y : ℕ) (hb : b ≤ q) :
    (x : ℚ) * (classDraw q c (b,h) / 2^346 * y) / ((q-c).factorial : ℚ) =
      ((if min b 1 = h ∧ c ≤ b then x*y else 0 : ℕ) : ℚ) /
        2^346 / ((q-b).factorial : ℚ) := by
  simp only [classDraw]
  by_cases good : min b 1 = h
  · rw [if_pos good,show (x : ℚ) * (drawFactor q c b / 2^346 * y) /
        ((q-c).factorial : ℚ) = x * y / 2^346 *
          (drawFactor q c b / ((q-c).factorial : ℚ)) by ring,sevenRatio c hb]
    by_cases le : c ≤ b <;> simp [good,le,div_eq_mul_inv]
  simp [good]

#print axioms sevenScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
