import Uniform2754ImagesBias
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
def decode : List ℕ → ℕ
 | [] => 0
 | x::xs => x + P_F * decode xs
theorem reconstruct (n x : ℕ) :
  decode (coefsOf n x) + P_F^n * (x / P_F^n) = x := by
 induction n generalizing x with
 | zero => simp [coefsOf,decode]
 | succ n ih =>
   rw [coefsOf,decode,pow_succ',←Nat.div_div_eq_div_mul, mul_assoc,add_assoc,←mul_add,ih]
   exact Nat.mod_add_div x P_F
end Alias29.U2754.Images
