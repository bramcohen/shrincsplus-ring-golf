import Uniform2752InteriorBandTariff
import Mathlib

/-! The run-size filter cannot reject a list whose multiplicities
are within the full site counts. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem run_count (J : List ℕ) (p : ℕ × ℕ) (hp : p ∈ runs J) :
    p.2 ≤ J.count p.1 := by
  induction J generalizing p with
  | nil => simp [runs] at hp
  | cons x xs ih =>
    have old (q) (hq : q ∈ runs xs) : q.2 ≤ (x :: xs).count q.1 := by
      rw [List.count_cons]
      exact (ih q hq).trans (Nat.le_add_right _ _)
    rw [runs] at hp
    cases h : runs xs with
    | nil =>
      rw [h] at hp
      simp only [List.mem_singleton] at hp
      subst p
      simp
    | cons q qs =>
      obtain ⟨y,n⟩ := q
      rw [h] at hp
      by_cases e : x = y
      · subst x
        simp only [if_true,List.mem_cons] at hp
        rcases hp with rfl | mem
        · have bound : n ≤ xs.count y := ih (y,n) (by rw [h]; simp)
          simpa [List.count_cons] using bound
        exact old _ (by rw [h]; exact List.mem_cons_of_mem _ mem)
      simp only [if_neg e] at hp
      rcases List.mem_cons.mp hp with rfl | mem
      · simp
      exact old _ (by rw [h]; exact mem)

#print axioms run_count
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
