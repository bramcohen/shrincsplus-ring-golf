import Uniform2754LightThreeReducedTotal

/-! UNTESTED. The exact load-three total is the sum of the 24 `threeUnits` rows (`threeTotal_eq`), so any
rowwise bound on `threeUnits` bounds the total. Row bounds come from `threeUnits_five_le` and the cached
rows; this module is only the summation. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
namespace FittedLoad

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem threeTotal_le (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (R : ℕ → Fin 3 → ℕ)
    (row : ∀ b, b < 8 → ∀ i, threeUnits base b i ≤ R b i) :
    ((three base).inputs 2).total 2 ≤
      ((List.range 24).map fun j => R (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  rw [threeTotal_eq base neutral]
  refine list_sum_map_le _ _ _ fun j hj => row (j/3) ?_ _
  have := List.mem_range.mp hj
  omega

#print axioms threeTotal_le
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
