import Uniform2752InteriorBandTariff
import Mathlib

/-! Lookup and normalization for rows with distinct keys. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
set_option autoImplicit false

def Clean (r : Row) := (r.map Prod.fst).Nodup

theorem absent {r : Row} {k : List ℕ} (miss : k ∉ r.map Prod.fst) : rget r k = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨a,b⟩ := p
    rw [List.map_cons,List.mem_cons,not_or] at miss
    unfold rget at *
    have e : (k == a) = false := beq_eq_false_iff_ne.mpr miss.1
    simp [List.lookup,e,ih miss.2]

theorem lookup {r : Row} (nd : Clean r) {p : List ℕ × ℕ} (h : p ∈ r) :
    rget r p.1 = p.2 := by
  induction r with
  | nil => contradiction
  | cons t r ih =>
    obtain ⟨a,b⟩ := t
    rw [Clean,List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp h with rfl|mem
    · simp [rget,List.lookup]
    have ne : a ≠ p.1 := fun eq => nd.1 (List.mem_map.mpr ⟨p,mem,eq.symm⟩)
    have tail := ih nd.2 mem
    unfold rget at *
    have e : (p.1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
    simp [List.lookup,e,tail]

theorem clean_add (r : Row) (k : List ℕ) (v : ℕ) (h : Clean r) :
    Clean (radd r k v) := by
  unfold radd
  split
  · have eq : (r.map fun p => if p.1 == k then (k,p.2+v) else p).map Prod.fst =
        r.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply]
      split
      · exact (eq_of_beq ‹_›).symm
      rfl
    rw [Clean,eq]
    exact h
  rename_i none
  have miss : k ∉ r.map Prod.fst := by
    intro mem
    obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
    exact none (List.any_eq_true.mpr ⟨p,hp,beq_of_eq e⟩)
  rw [Clean,List.map_append,List.map_singleton]
  refine List.nodup_append.mpr ⟨h,List.nodup_singleton _,?_⟩
  intro x hx y hy e
  rw [List.mem_singleton.mp hy] at e
  change x = k at e
  exact miss (e ▸ hx)

#print axioms clean_add
#print axioms lookup
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
