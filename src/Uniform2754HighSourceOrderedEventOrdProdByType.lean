import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
/-!
Counting a product by type (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

For the per-type accounting of `Pf = prod_{j < m} f (ty j)` (`Pf_eq_prod` of OrdCertTable): a type assignment `ty : N -> T` on a finite type `T`
and a table `g : T -> Q` give
* `prodByType_eq` : `prod_{j < m} g (ty j) = prod_{t : T} g t ^ #{j < m | ty j = t}`,
* `prodByType_le` : if `0 <= g t <= B t` for every type `t` then `prod_{j < m} g (ty j) <= prod_{t : T} B t ^ #{j < m | ty j = t}`.
No Mathlib import beyond the three modules above.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem prodByType_eq {T : Type} [Fintype T] [DecidableEq T] (ty : ℕ → T) (g : T → ℚ) (m : ℕ) :
    ∏ j ∈ Finset.range m, g (ty j) = ∏ t : T, g t ^ ((Finset.range m).filter (fun j => ty j = t)).card := by
  rw [Finset.prod_comp]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro t _ ht
  have h : (Finset.range m).filter (fun j => ty j = t) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro j hj hjt
    exact ht (Finset.mem_image.2 ⟨j, hj, hjt⟩)
  rw [h]
  simp

theorem prodByType_le {T : Type} [Fintype T] [DecidableEq T] (ty : ℕ → T) (g B : T → ℚ)
    (hg0 : ∀ t, 0 ≤ g t) (hgB : ∀ t, g t ≤ B t) (m : ℕ) :
    ∏ j ∈ Finset.range m, g (ty j) ≤ ∏ t : T, B t ^ ((Finset.range m).filter (fun j => ty j = t)).card := by
  rw [← prodByType_eq ty B m]
  exact Finset.prod_le_prod (fun j _ => hg0 _) (fun j _ => hgB _)

#print axioms prodByType_eq
#print axioms prodByType_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
