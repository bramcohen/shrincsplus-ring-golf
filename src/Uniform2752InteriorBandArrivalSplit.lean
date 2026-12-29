import Uniform2752InteriorBandArrivalProduct
import Uniform2752InteriorFoldRecur

/-! Split the first coordinate of an ordered tuple of extra
arrivals. The deductions may be computed in a different order
on every tuple, including tuples with repeated dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset InteriorFoldRecur
noncomputable section
set_option autoImplicit false

variable {D : Type} {n : ℕ} (p : D → ℚ) (P c : ℚ)

def bill (xs : Fin (n+1) → D) (order : Equiv.Perm (Fin (n+1))) :=
  ∏ i, net (p (xs (order i))) c i.val

theorem first (cap : ∀ d, p d ≤ P) (xs : Fin (n+1) → D) (order : Equiv.Perm (Fin (n+1))) :
    bill p c xs order ≤ net (p (xs 0)) c 0 * tail (n := n) P c := by
  have h := dated (fun i => p (xs (order i))) P c (fun _ => cap _) (order.symm 0)
  rw [order.apply_symm_apply] at h
  exact h

variable [Fintype D]

theorem split_sum (cap : ∀ d, p d ≤ P)
    (order : (Fin (n+1) → D) → Equiv.Perm (Fin (n+1)))
    (w : (Fin (n+1) → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    (∑ xs, w xs * bill p c xs (order xs)) ≤
      ∑ d, (∑ ys : Fin n → D, w (Fin.cons d ys)) * net (p d) c 0 * tail (n := n) P c := by
  rw [InteriorFoldRecur.sum_cons]
  refine sum_le_sum fun d _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun ys _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nn _)
  simpa only [Fin.cons_zero] using first p P c cap (Fin.cons d ys) (order (Fin.cons d ys))

#print axioms split_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
