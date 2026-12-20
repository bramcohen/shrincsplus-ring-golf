import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

def vector (B n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * B^i

theorem vector_step (B n : ℕ) (f : ℕ → ℕ) :
    vector B (n+1) f = f 0 + vector B n (fun i => f (i+1)) * B := by
  rw [vector,vector,sum_range_succ',add_comm,pow_zero,mul_one]
  simp only [pow_succ,←mul_assoc,←sum_mul]

/-- The radix-one total bounds every digit, as in Shadow.Convolution. -/
theorem digit {n B i : ℕ} (f : ℕ → ℕ) (hi : i < n) (h : vector 1 n f < B) :
    vector B n f / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [vector_step] at h
      rw [vector_step,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [vector_step,mul_one] at h
      rw [vector_step,pow_succ',←Nat.div_div_eq_div_mul,mul_comm _ B,
        Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show f 0 < B by omega),zero_add]
      exact ih (fun i => f (i+1)) (by omega) (by omega)

#print axioms digit
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
