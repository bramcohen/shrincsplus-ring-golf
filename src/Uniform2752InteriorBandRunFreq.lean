import Uniform2752InteriorBandRunEq

/-! The frequency of a weight is its unique run length. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff
set_option autoImplicit false

variable {rs : List (ℕ × ℕ)} {b : ℕ}

theorem weight_mem (h : b ∈ expand rs) : b ∈ rs.map Prod.fst := by
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp h
  exact List.mem_map.mpr ⟨p,hp,(List.mem_replicate.mp e).2.symm⟩

theorem frequency (nd : (rs.map Prod.fst).Nodup) {p : ℕ × ℕ} (hp : p ∈ rs) :
    (expand rs).count p.1 = p.2 := by
  induction rs with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    change (List.replicate t.2 t.1 ++ expand ts).count _ = _
    rw [List.count_append]
    rcases List.mem_cons.mp hp with rfl|mem
    · have missing : p.1 ∉ expand ts := fun h => nd.1 (weight_mem h)
      simp [List.count_eq_zero_of_not_mem missing]
    have ne : t.1 ≠ p.1 := fun h => nd.1 (List.mem_map.mpr ⟨p,mem,h.symm⟩)
    rw [ih nd.2 mem]
    simp [List.count_replicate,ne]

theorem nodup (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·)) :
    ((runs xs).map Prod.fst).Nodup :=
  (strict xs sorted).imp (fun h => ne_of_lt h)

theorem exact_run (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    {p : ℕ × ℕ} (hp : p ∈ runs xs) : xs.count p.1 = p.2 := by
  simpa only [expand_runs] using frequency (nodup xs sorted) hp

#print axioms exact_run
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
