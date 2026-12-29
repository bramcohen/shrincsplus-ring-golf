import Uniform2752InteriorBandActualBound

/-! Dominate the grouped selection price by summing a majorant
over the listed terms. Repeated entries or equal vectors are safe. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Uniform2752InteriorBandTariff
open scoped Classical
set_option autoImplicit false

private theorem list_sum {X : Type} [DecidableEq X] (xs : List X) (g : X → ℚ)
    (nonneg : ∀ x ∈ xs, 0 ≤ g x) : ∑ x ∈ xs.toFinset, g x ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y h => nonneg y (List.mem_cons_of_mem _ h))
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases mem : x ∈ xs.toFinset
    · rw [insert_eq_of_mem mem]
      exact ih.trans (le_add_of_nonneg_left (nonneg x (by simp)))
    rw [sum_insert mem]
    exact add_le_add le_rfl ih

theorem majorant (u : ℕ) (T : Terms) (p : Kind → ℚ) (j : Counts)
    (g : List ℕ × ℕ → ℚ)
    (nonneg : ∀ t ∈ T, 0 ≤ g t)
    (each : ∀ t ∈ T, j ≤ vector t.1 →
      let b := vector t.1
      (ways (peak b) b j : ℚ) * ((t.2 : ℚ) / u * units p b) ≤ g t) :
    charge u T p j ≤ (T.map g).sum := by
  let F := fun b => T.toFinset.filter fun t => vector t.1 = b
  have into (t) (ht : t ∈ T.toFinset) : vector t.1 ∈ keys T :=
    mem_image_of_mem (fun a : List ℕ × ℕ => vector a.1) ht
  refine le_trans ?_ (list_sum T g nonneg)
  rw [← sum_fiberwise_of_maps_to into]
  have pos (b) (_ : b ∈ keys T) : 0 ≤ ∑ t ∈ F b, g t :=
    sum_nonneg fun t ht => nonneg t (List.mem_toFinset.mp (mem_filter.mp ht).1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun b => j ≤ b) (keys T)) (fun b hb _ => pos b hb))
  unfold charge total
  refine sum_le_sum fun b hb => ?_
  obtain ⟨mem,le⟩ := mem_filter.mp hb
  obtain ⟨a,ha,e⟩ := mem_image.mp mem
  have ne : (F b).Nonempty := ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup' ne Prod.snd
  have hnum : num T b = t.2 := (sup'_eq_sup ne Prod.snd).symm.trans eq
  have h := mem_filter.mp ht
  have vec : vector t.1 = b := h.2
  have he := each t (List.mem_toFinset.mp h.1) (vec.symm ▸ le)
  dsimp only at he
  rw [vec] at he
  rw [coeff,hnum]
  exact he.trans (single_le_sum (f := g) (fun x hx =>
    nonneg x (List.mem_toFinset.mp (mem_filter.mp hx).1)) ht)

#print axioms majorant
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
