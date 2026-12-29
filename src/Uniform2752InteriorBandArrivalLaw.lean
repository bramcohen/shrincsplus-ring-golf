import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Uniform2752InteriorBandArrivalSplit
import Mathlib.Tactic.Positivity

/-! Extract the bit, site and factorial factors for one
distinguished extra arrival. B is the position denominator. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
noncomputable section
set_option autoImplicit false

variable {D : Type} [Fintype D] {n : ℕ} {B : ℚ}

def divisor (B : ℚ) (n : ℕ) : ℚ := (2*B)^n * n.factorial

def forced (B : ℚ) (w : (Fin (n+1) → D) → ℚ) (d : D) :=
  (∑ ys : Fin n → D, w (Fin.cons d ys)) / divisor B n

theorem divisor_step (B : ℚ) (n : ℕ) :
    divisor B (n+1) = divisor B n * (2*B*(n+1)) := by
  simp only [divisor,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem law_bound (p : D → ℚ) (P c : ℚ) (cap : ∀ d, p d ≤ P) (pos : 0 < B)
    (order : (Fin (n+1) → D) → Equiv.Perm (Fin (n+1)))
    (w : (Fin (n+1) → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    (∑ xs, w xs * bill p c xs (order xs)) / divisor B (n+1) ≤
      ∑ d, forced B w d * net (p d) c 0 / (2*B*(n+1)) * tail (n := n) P c := by
  have den : 0 ≤ divisor B (n+1) := by unfold divisor; positivity
  refine (div_le_div_of_nonneg_right (split_sum p P c cap order w nn) den).trans ?_
  rw [divisor_step,div_eq_mul_inv,sum_mul]
  exact le_of_eq (sum_congr rfl fun d _ => by
    simp only [forced,div_eq_mul_inv,mul_inv_rev]
    ring)

/-- When the compulsory arrival is already in the law, take
the maximum for all extras. This covers zero extras as well. -/
theorem compulsory (p : D → ℚ) (P c : ℚ) (cap : ∀ d, p d ≤ P) (pos : 0 < B)
    (order : (Fin n → D) → Equiv.Perm (Fin n))
    (w : (Fin n → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    (∑ xs, w xs * ∏ i, net (p (xs (order xs i))) c i.val) / divisor B n ≤
      ((∑ xs, w xs) / divisor B n) * ∏ i : Fin n, net P c i.val := by
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by unfold divisor; positivity)
  refine sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ (nn xs)
  exact prod_le_prod (fun _ _ => le_max_right _ _) (fun i _ => net_le (cap _) c i.val)

#print axioms compulsory
#print axioms law_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
