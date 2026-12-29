import Uniform2752InteriorBandOrderMerge

/-! With ordered input, groupItems puts every item with a given
key in one group. No key injectivity is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

def bucket (k : ℕ) (xs : List Item) := xs.filter fun t => t.1 == k

theorem first_bucket (x : Item) (xs : List Item)
    (ord : ordered Prod.fst (x :: xs)) :
    ∃ tail, groupItems (x :: xs) = (x :: bucket x.1 xs) :: tail := by
  induction xs generalizing x with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨rest,e⟩ := ih y tail
    rw [groupItems,e]
    by_cases eq : x.1 = y.1
    · simp [eq,bucket]
    have xy := lt_of_le_of_ne (low y List.mem_cons_self) eq
    have z : bucket x.1 (y :: ys) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro t ht
      have gt : x.1 < t.1 := by
        rcases List.mem_cons.mp ht with rfl | mem
        · exact xy
        exact xy.trans_le ((List.pairwise_cons.mp tail).1 t mem)
      simp [Ne.symm (ne_of_lt gt)]
    rw [z]
    simp [eq]

theorem grouped (k : ℕ) (xs : List Item) (ord : ordered Prod.fst xs)
    (ne : bucket k xs ≠ []) : bucket k xs ∈ groupItems xs := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    by_cases eq : x.1 = k
    · subst k
      obtain ⟨rest,e⟩ := first_bucket x xs ord
      rw [e]
      simp [bucket]
    have e : bucket k (x :: xs) = bucket k xs := by simp [bucket,eq]
    rw [e] at ne ⊢
    have mem := ih (List.pairwise_cons.mp ord).2 ne
    rw [groupItems]
    cases xs with
    | nil => exact (ne rfl).elim
    | cons y ys =>
      obtain ⟨rest,g⟩ := first_bucket y ys (List.pairwise_cons.mp ord).2
      rw [g] at mem ⊢
      by_cases h : x.1 = y.1
      · have tail : bucket k (y :: ys) ∈ rest := by
          rcases List.mem_cons.mp mem with b|m
          · have hy : y ∈ bucket k (y :: ys) := by rw [b]; simp
            exact (eq (h.trans (eq_of_beq (List.mem_filter.mp hy).2))).elim
          exact m
        simp [h,tail]
      simp only [if_neg h]
      exact List.mem_cons_of_mem _ mem

#print axioms grouped
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
