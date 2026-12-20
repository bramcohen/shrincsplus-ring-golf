import Uniform2754CarrierShiftSum

/-! Reserve headroom for the physical menu on the last projection.
Compare multiples of the packed totals before extracting each digit. -/
namespace Uniform2754.CarrierPacked
open Polynomial IncompleteKronecker
noncomputable section
set_option exponentiation.threshold 512
variable {n : ℕ}

def acceptsMargin (b a d : ℕ) (ps : List (Part n)) (v : List ℕ) :=
  decide (a * evaluate 1 ps < base b) && decide (d * target 1 v < base b) &&
    check b n (a * evaluate (base b) ps % (base b)^n) (d * target (base b) v)

theorem acceptedMargin {b a d : ℕ} {ps : List (Part n)} {v : List ℕ}
    (ok : acceptsMargin b a d ps v = true) (q : ℕ) (hq : q < n) :
    a * (ps.map (fun p => p.cost q)).sum ≤ d * (v[q]?.getD 0 * 2^277) := by
  let P := C a * total ps
  let Q := C d * goal v
  have hp (x : ℕ) : P.eval x = a * evaluate x ps := by unfold P; rw [eval_mul,eval_C,total_eval]
  have hq' (x : ℕ) : Q.eval x = d * target x v := by unfold Q; rw [eval_mul,eval_C,goal_eval]
  simp only [acceptsMargin,Bool.and_eq_true,decide_eq_true_eq,← hp,← hq'] at ok
  refine (Nat.mul_le_mul_left a (costs ps q hq)).trans ?_
  rw [← goal_coeff,← coeff_C_mul,← coeff_C_mul,← kron_decode _ _ ok.1.1 q,
    ← kron_decode _ _ ok.1.2 q]
  have m := ok.2
  rw [check,mask_eq] at m
  have h := accepted m q hq
  have e := digit_eq b n (P.eval (base b)) 0 q hq
  simp only [digit,pow_zero,Nat.div_one,mul_zero,zero_add] at e
  rw [limb,e] at h
  exact h

#print axioms acceptedMargin
end
end Uniform2754.CarrierPacked
