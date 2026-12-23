import Uniform2754IncompleteD1RateDot

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (vecDigit digitVec)

theorem innerDigit {d t : ℕ} (hd : d < t) (w i x : ℕ) :
    digit w d (digit (t*w) i x) = digit w (i*t+d) x := by
  have bound (j : ℕ) (_ : j < t) : digit w j (x / 2^(i*(t*w))) < 2^w :=
    Nat.mod_lt _ (by positivity)
  rw [show digit (t*w) i x = x / 2^(i*(t*w)) % 2^(t*w) from rfl,
    ←vecDigit,digitVec bound hd,digit,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul,Nat.mul_assoc]

#print axioms innerDigit
end Uniform2754.D1.Fresh
