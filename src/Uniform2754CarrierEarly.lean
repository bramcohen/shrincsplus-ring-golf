import Uniform2754CarrierRestore
import Uniform2754CarrierShift

/-! Project center subtotals by the inverse factorial of the center
count. Multiplying the running total by the next center count clears
all denominators without a table of factorial quotients. -/
namespace Uniform2754.CarrierEarly
open Finset CarrierDerivative CarrierPacked
noncomputable section
set_option exponentiation.threshold 512
set_option maxHeartbeats 1600000

def amount (c i : ℕ) := field (c / 2^(20*i))

def fold (c : ℕ) : ℕ → ℕ
  | 0 => amount c 0
  | i+1 => (i+1) * fold c i + amount c (i+1)

theorem fold_eq (c q : ℕ) :
    (fold c q : ℚ) = (q.factorial : ℚ) *
      ∑ i ∈ range (q+1), (amount c i : ℚ) / i.factorial := by
  induction q with
  | zero => simp [fold]
  | succ q ih =>
    have pos : ((q+1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [fold,Nat.cast_add,Nat.cast_mul,ih,sum_range_succ _ (q+1),mul_add,
      mul_comm _ ((amount c (q+1) : ℚ) / _),div_mul_cancel₀ _ pos,
      Nat.factorial_succ,Nat.cast_mul,mul_assoc]

def subtotal (cs : List ℕ) (q : ℕ) :=
  ∑ i ∈ range (q+1), (amount (cs[q]?.getD 0) i : ℚ) / 2^144 / i.factorial

def accepts (n : ℕ) (cs targets : List ℕ) :=
  every (fun q => decide (fold (cs[q]?.getD 0) q ≤ targets[q]?.getD 0 * q.factorial * 2^37)) n

theorem accepted {n : ℕ} {cs targets : List ℕ} (ok : accepts n cs targets = true)
    (q : ℕ) (hq : q < n) :
    subtotal cs q ≤ (targets[q]?.getD 0 : ℚ) / 2^107 := by
  have h := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true (every_true _ ok q hq))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,fold_eq] at h
  rw [show (targets[q]?.getD 0 : ℚ) * q.factorial * 2^37 =
    (q.factorial : ℚ) * ((targets[q]?.getD 0 : ℚ) * 2^37) by ring] at h
  have le := le_of_mul_le_mul_left h (by exact_mod_cast Nat.factorial_pos q)
  refine le_trans ?_ ((div_le_div_of_nonneg_right le
    (by positivity : (0:ℚ) ≤ 2^144)).trans_eq (by ring))
  unfold subtotal
  conv_rhs => rw [div_eq_mul_inv,sum_mul]
  exact sum_le_sum fun i _ => le_of_eq (by ring)

#print axioms accepted
end
end Uniform2754.CarrierEarly
