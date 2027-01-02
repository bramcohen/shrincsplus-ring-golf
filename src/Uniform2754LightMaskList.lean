import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
/-!
UNTESTED (not built by the author).

The sixteen masks as a numeric loop: `maskOf k` is the subset of `Fin 4` with the bits of `k`, and `sum_masks` rewrites
a sum over all subsets of `Fin 4` as a sum over `k < 16`.  The bijection facts are closed by kernel evaluation, so
the mask sums of the b7 tariff are computed from the definitions with no stored table.  Complete proof.
-/
open Finset
namespace LightMaskList

def maskOf (k : ℕ) : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => k.testBit i.val)

theorem maskOf_surj : ∀ m : Finset (Fin 4), ∃ k < 16, maskOf k = m := by decide +kernel

theorem maskOf_inj : ∀ a < 16, ∀ b < 16, maskOf a = maskOf b → a = b := by decide +kernel

theorem sum_masks {R : Type*} [AddCommMonoid R] (f : Finset (Fin 4) → R) :
    ∑ m : Finset (Fin 4), f m = ∑ k ∈ range 16, f (maskOf k) := by
  symm
  refine Finset.sum_bij (fun k _ => maskOf k) (fun k _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    exact maskOf_inj a (mem_range.mp ha) b (mem_range.mp hb) h
  · intro m _
    obtain ⟨k, hk, e⟩ := maskOf_surj m
    exact ⟨k, mem_range.mpr hk, e⟩

#print axioms sum_masks
end LightMaskList
