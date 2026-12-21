import Uniform2754IncompleteD1ActionSums

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n : ℕ} {F G : Fin n → ℕ}

def fees (F : Fin n → ℕ) : ℚ := ∏ i, (F i : ℚ)

def replaceFee (F : Fin n → ℕ) (i : Fin n) (v : ℕ) :=
  fun u => if u = i then v else F u

theorem replaceFees (F : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    fees (replaceFee F i v) * F i = fees F * v := by
  unfold fees
  rw [←prod_erase_mul _ _ (mem_univ i),
    ←prod_erase_mul univ (fun b => (F b : ℚ)) (mem_univ i)]
  have eq : ∏ b ∈ univ.erase i, (replaceFee F i v b : ℚ) =
      ∏ b ∈ univ.erase i, (F b : ℚ) :=
    prod_congr rfl fun b hb => by rw [replaceFee,if_neg (mem_erase.mp hb).1]
  rw [eq,replaceFee,if_pos rfl,mul_right_comm]

theorem replaceTwo (F : Fin n → ℕ) {i o : Fin n} (ne : i ≠ o) (v w : ℕ) :
    fees (replaceFee (replaceFee F i v) o w) * (F i * (F o : ℚ)) =
      fees F * (v * (w : ℚ)) := by
  have step := replaceFees (replaceFee F i v) o w
  rw [show replaceFee F i v o = F o from if_neg ne.symm] at step
  rw [mul_comm (F i : ℚ),←mul_assoc,step,mul_right_comm _ (w : ℚ),replaceFees,mul_assoc]

theorem feeBudget {p w r b c : ℚ} (budget : p * fees F ≤ w)
    (paid : fees G * c = fees F * b) (pos : 0 < c) (hn : 0 ≤ b) (hr : 0 ≤ r) :
    (p * r) * fees G ≤ w * b * r / c := by
  rw [le_div_iff₀ pos,mul_assoc,paid]
  calc
    _ = (p * fees F) * b * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget hn) hr

theorem actionAllowance {weightBefore weightAfter cost charge w : ℚ}
    (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (m : Marks) (a : Move)
    (nn : ∀ z, 0 ≤ f z) (hw : 0 ≤ w) (pos : 0 < cost)
    (bound : weightAfter ≤ weightBefore * (cost * charge)) :
    weightAfter * (w * multiplier price r t s m a / cost * f (target r t s m a)) ≤
      weightBefore * w * charge * actionValue price r t f s m a := by
  have hn : 0 ≤ multiplier price r t s m a := by
    unfold multiplier
    dsimp only
    split <;> positivity
  refine (mul_le_mul_of_nonneg_right bound (mul_nonneg
    (div_nonneg (mul_nonneg hw hn) pos.le) (nn _))).trans ?_
  apply le_of_eq
  unfold actionValue
  field_simp

#print axioms feeBudget
#print axioms actionAllowance
#print axioms replaceTwo
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
