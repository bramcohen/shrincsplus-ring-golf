import Uniform2754HighSourceOrderedEventOrdPackStay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (z : ℕ) (w : Days → ℕ)

def rates : ℕ → Days → Bool → ℕ
  | 0, T, c => w T * z^c.toNat
  | n+1, T, c =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    if c then
      if S d then 1024 * rates n (insert d T) true
      else 1024 * (rates n T false + rates n T true)
    else retained k a p S d * rates n T false + arrival k (a+d.val) * rates n T true

theorem rates_eq (W n : ℕ) (T : Days) (c : Bool) :
    winValue k a p S z (fun T => (w T : ℚ) / W) n T c =
      (rates k a p S z w n T c : ℚ) / (W * (2048:ℚ)^n) := by
  induction n generalizing T c with
  | zero =>
    simp only [winValue,rates,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,div_mul_eq_mul_div]
  | succ n ih =>
    rw [winValue,rates]
    dsimp only
    simp only [ih]
    split_ifs <;> simp only [rate_eq,stay_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      pow_succ,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem rates_mono (n : ℕ) (T : Days) (c : Bool) :
    rates k a p S 0 w n T c ≤ rates k a p S 1 w n T c := by
  induction n generalizing T c with
  | zero => cases c <;> simp [rates]
  | succ n ih =>
    rw [rates,rates]
    dsimp only
    split_ifs
    · exact Nat.mul_le_mul_left _ (ih _ _)
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add (ih _ _) (ih _ _))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _)) (Nat.mul_le_mul_left _ (ih _ _))

#print axioms rates_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
