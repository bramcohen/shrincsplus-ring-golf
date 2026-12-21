import Uniform2754IncompleteD1FeeUpdate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n : ℕ} {F G : Fin n → ℕ}

theorem feeCap {p w r b c : ℚ} (budget : p * fees F ≤ w)
    (paid : fees G * c ≤ fees F * b) (pos : 0 < c) (hn : 0 ≤ b) (hr : 0 ≤ r)
    (hp : 0 ≤ p) :
    (p * r) * fees G ≤ w * b * r / c := by
  rw [le_div_iff₀ pos,mul_assoc]
  calc
    _ ≤ (p*r) * (fees F * b) := mul_le_mul_of_nonneg_left paid (mul_nonneg hp hr)
    _ = (p * fees F) * b * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget hn) hr

theorem replaceCap (F : Fin n → ℕ) (i : Fin n) (v : ℕ) (pos : 1 ≤ F i) :
    fees (replaceFee F i v) ≤ fees F * v := by
  rw [←replaceFees]
  exact le_mul_of_one_le_right (by unfold fees; positivity) (by exact_mod_cast pos)

#print axioms feeCap
#print axioms replaceCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
