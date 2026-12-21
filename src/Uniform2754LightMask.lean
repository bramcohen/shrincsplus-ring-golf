import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2754LightCost
/-!
UNTESTED (not built by the author).

Sums over the sixteen masks `Finset (Fin 4)` as sums over their codes `0 .. 15`:
`maskOf n = {i | bit i of n}`; `maskSum g : ∑ d, g d = sumTo (fun n => g (maskOf n)) 16`.
Kept free of `Classical` so that `decide +kernel` sees the plain `Finset (Fin 4)` equality.
-/
namespace Uniform2754.LightCost
open Finset

def maskOf (n : ℕ) : Finset (Fin 4) := univ.filter (fun i => n.testBit i.val = true)

theorem maskOf_image : (range 16).image maskOf = (univ : Finset (Finset (Fin 4))) := by
  decide +kernel

theorem maskOf_inj : ∀ a ∈ range 16, ∀ b ∈ range 16, maskOf a = maskOf b → a = b := by
  decide +kernel

theorem sumTo_eq_range (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

theorem maskSum (g : Finset (Fin 4) → ℕ) :
    ∑ d : Finset (Fin 4), g d = sumTo (fun n => g (maskOf n)) 16 := by
  rw [sumTo_eq_range]
  conv_lhs => rw [← maskOf_image]
  exact sum_image (fun a ha b hb h => maskOf_inj a ha b hb h)

#print axioms maskSum

end Uniform2754.LightCost
