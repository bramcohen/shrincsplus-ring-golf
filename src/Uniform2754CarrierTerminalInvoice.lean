import Uniform2754CarrierRestore
import Mathlib.Tactic.FieldSimp

/-! A single integer denominator clears every invoice and the stamp
factorial. Entries above total degree four vanish. -/
namespace Uniform2754.CarrierTerminal
open Finset CarrierDerivative
noncomputable section
set_option maxHeartbeats 1800000

abbrev Invoice := ℕ → ℕ → ℕ

def denominator : ℕ := 1020^5 * Nat.factorial 4

def item (v : Invoice) (a b : ℕ) :=
  if a+b ≤ 4 then v a b * (denominator / (1020^(1+a+b) * b.factorial)) else 0

def fee (v : Invoice) (a b : ℕ) : ℚ :=
  if a+b ≤ 4 then (v a b : ℚ) / 1020^(1+a+b) else 0

def seed (v : Invoice) (i b : ℕ) :=
  total (fun a => i.choose a * item v a b) (i+1)

theorem item_eq (v : Invoice) (a b : ℕ) :
    fee v a b * denominator = (item v a b : ℚ) * b.factorial := by
  by_cases ok : a+b ≤ 4
  · let d := 1020^(1+a+b) * b.factorial
    have dv : d ∣ denominator := Nat.mul_dvd_mul
      (pow_dvd_pow 1020 (by omega : 1+a+b ≤ 5)) (Nat.factorial_dvd_factorial (by omega))
    have eq : (denominator : ℚ) =
        (1020:ℚ)^(1+a+b) * b.factorial * (↑(denominator / d) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' dv).symm
    rw [fee,item,if_pos ok,if_pos ok,Nat.cast_mul,eq]
    unfold d
    field_simp
  · simp [fee,item,ok]

theorem choose_eq (l b : ℕ) (hb : b ≤ l) :
    (l.choose b : ℚ) * b.factorial * (l-b).factorial = l.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb

def initial (v : Invoice) (coeff : ℕ → ℕ → ℕ) (i l m : ℕ) :=
  total (fun b => seed v i b * coeff (l-b) m) (l+1)

theorem initial_eq (v : Invoice) (coeff : ℕ → ℕ → ℕ) (i l m : ℕ) :
    (∑ a ∈ range (i+1), ∑ b ∈ range (l+1),
      ((i.choose a : ℚ) * l.choose b * fee v a b) *
        ((coeff (l-b) m * (l-b).factorial : ℕ) : ℚ)) * denominator =
      (initial v coeff i l m : ℚ) * l.factorial := by
  rw [sum_comm]
  simp only [initial,seed,total_eq,Nat.cast_sum,Nat.cast_mul,sum_mul]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a _ => ?_
  rw [mul_right_comm _ _ (denominator : ℚ),mul_assoc _ (fee v a b),item_eq]
  rw [← choose_eq l b (Nat.le_of_lt_succ (mem_range.mp hb))]
  ring

#print axioms initial_eq
end
end Uniform2754.CarrierTerminal
