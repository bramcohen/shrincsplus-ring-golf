import Uniform2754HighSourceOrderedEventOrdPackRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (w : Days → ℕ)
  {W : ℕ} (hw : ∀ T, w T ≤ W)

include hw
theorem rates_le (n : ℕ) (T : Days) (c : Bool) :
    rates k a p S 1 w n T c ≤ W * 2048^n := by
  induction n generalizing T c with
  | zero => simpa [rates] using hw T
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    rw [rates,pow_succ,←mul_assoc]
    dsimp only
    split_ifs
    · exact (Nat.mul_le_mul_left 1024 (ih (insert d T) true)).trans
        (by rw [mul_comm 1024]; exact Nat.mul_le_mul_left _ (by decide))
    · apply (Nat.mul_le_mul_left 1024 (Nat.add_le_add (ih T false) (ih T true))).trans
      exact le_of_eq (by ring)
    apply (Nat.add_le_add
      (Nat.mul_le_mul_left (retained k a p S d) (ih T false))
      (Nat.mul_le_mul_left (arrival k (a+d.val)) (ih T true))).trans
    rw [←add_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (retained_limit k a p S d)

theorem pair_cap (m n B : ℕ) (h : (W * 2048^4)^(m+n) < B) :
    (rates k a p S 1 w 4 ∅ true)^m * (rates k a p S 1 w 4 ∅ false)^n < B := by
  rw [pow_add] at h
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.pow_le_pow_left (rates_le k a p S w hw 4 ∅ true) m)
    (Nat.pow_le_pow_left (rates_le k a p S w hw 4 ∅ false) n)) h

#print axioms pair_cap
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
