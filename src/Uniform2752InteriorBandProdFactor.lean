import Uniform2752InteriorBandLift
import Uniform2752InteriorBandPortionEq

/-! The integer multiplier computed by parts equals the product
of extension counts over the eight grid classes. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Finset Uniform2752InteriorBandTariff Grid
set_option autoImplicit false

theorem extension_product (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    (ok : regular xs) (j : Counts) :
    ((runs xs).map (factor (xs.foldl max 0) (lift j))).prod =
      ways (peak (vector xs)) (vector xs) j := by
  by_cases nil : xs = []
  · subst xs
    simp [runs,ways,choices,vector]
  let ids := ((runs xs).map Prod.fst).map idx
  let f := choices (capacity (peak (vector xs))) (vector xs) j
  have nd : ids.Nodup := List.Nodup.map_on (fun a ha b hb e =>
    (ok a ((labels xs).subset ha)).symm.trans
      ((congrArg width e).trans (ok b ((labels xs).subset hb)))) (nodup xs sorted)
  have outside (i : Kind) (_ : i ∈ univ) (hi : i ∉ ids.toFinset) : f i = 1 := by
    have miss : width i ∉ xs := by
      intro h
      have h' := weight_mem (rs := runs xs) (b := width i) (by rw [expand_runs];exact h)
      exact hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨width i,h',inverse i⟩))
    simp [f,choices,vector,List.count_eq_zero_of_not_mem miss]
  change _ = ∏ i, f i
  rw [← prod_subset (subset_univ ids.toFinset) outside,List.prod_toFinset f nd,highest ok nil]
  unfold ids
  rw [List.map_map,List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have eq := ok p.1 ((labels xs).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have lj : lift j p.1 = j (idx p.1) := if_pos eq
  simp only [Function.comp_apply,f,choices,capacity,vector,eq,exact_run xs sorted hp,factor,lj]

#print axioms extension_product
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
