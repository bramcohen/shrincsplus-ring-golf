import Mathlib
import Uniform2752InteriorBandTariff

/-! Expanding runs recovers the original weights. Ordered input
yields strictly increasing run labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open List Uniform2752InteriorBandTariff
set_option autoImplicit false

def expand (rs : List (ℕ × ℕ)) := rs.flatMap fun p => List.replicate p.2 p.1

theorem expand_runs (xs : List ℕ) : expand (runs xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [runs]
    cases h : runs xs with
    | nil => rw [h] at ih; rw [← ih]; rfl
    | cons p rs =>
      obtain ⟨y,n⟩ := p
      rw [h] at ih
      rw [← ih]
      by_cases eq : x = y
      · subst x
        simp [expand,List.replicate_succ]
      simp [expand,eq]

theorem labels (xs : List ℕ) :
    (runs xs).map Prod.fst <+ xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [runs]
    cases h : runs xs with
    | nil =>
      rw [h] at ih
      exact ih.cons_cons _
    | cons p rs =>
      obtain ⟨y,n⟩ := p
      rw [h] at ih
      by_cases eq : x = y
      · subst x
        simp only [if_true,List.map_cons]
        exact ih.cons _
      simp only [if_neg eq,List.map_cons]
      exact ih.cons_cons _

theorem strict (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·)) :
    ((runs xs).map Prod.fst).Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨lo,ord⟩ := List.pairwise_cons.mp sorted
    have hs := ih ord
    have sub := (labels xs).subset
    rw [runs]
    cases h : runs xs with
    | nil => simp
    | cons p rs =>
      obtain ⟨y,n⟩ := p
      rw [h,List.map_cons] at hs sub
      by_cases eq : x = y
      · subst x
        simp only [if_true,List.map_cons]
        exact hs
      simp only [if_neg eq,List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_,hs⟩
      have xy := lt_of_le_of_ne (lo y (sub (List.mem_cons_self))) eq
      intro z hz
      rcases List.mem_cons.mp hz with e|mem
      · exact e.symm ▸ xy
      exact xy.trans ((List.pairwise_cons.mp hs).1 z mem)

#print axioms expand_runs
#print axioms strict
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
