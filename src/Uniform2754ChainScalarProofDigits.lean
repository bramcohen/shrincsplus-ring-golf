import Uniform2754ChainScalarProof
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem extract {B : ℕ} (pos : 0 < B) (n : ℕ) (f : ℕ → ℕ)
    (size : ∀ i < n, f i < B) (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, f j * B^j) / B^i % B = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have eq : (∑ j ∈ range (n+1), f j * B^j) =
        f 0 + B * ∑ j ∈ range n, f (j+1) * B^j := by
      rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
      apply congrArg (f 0 + ·)
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [eq]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (size 0 (by omega))]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (size 0 (by omega)),zero_add]
      exact ih (fun j => f (j+1)) (by intro j hj; exact size _ (by omega)) i (by omega)

#print axioms extract
end Uniform2754.ChainScalarProof
