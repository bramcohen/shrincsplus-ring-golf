import Uniform2752InteriorBandTariff
import Mathlib

/-! Enumeration of nondecreasing tuples of small weights. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem enumerate (ts J : List ℕ) (fuel : ℕ)
    (ordered : ts.Pairwise (· < ·)) (sorted : J.Pairwise (· ≤ ·))
    (pool : ∀ x ∈ J, x ∈ ts) (enough : ts.length + J.length < fuel) :
    J ∈ cwrAux fuel ts J.length := by
  induction fuel generalizing ts J with
  | zero => omega
  | succ f ih =>
    cases J with
    | nil => simp [cwrAux]
    | cons x xs =>
      cases ts with
      | nil => exact (List.not_mem_nil (pool x (by simp))).elim
      | cons t ts =>
        simp only [List.length_cons] at enough
        rw [List.length_cons,cwrAux,List.mem_append]
        obtain ⟨h,hs⟩ := List.pairwise_cons.mp sorted
        by_cases eq : x = t
        · subst x
          exact Or.inl (List.mem_map.mpr ⟨xs,ih _ _ ordered hs
            (fun y hy => pool y (List.mem_cons_of_mem _ hy))
            (by simp only [List.length_cons]; omega),rfl⟩)
        obtain ⟨ht,ord⟩ := List.pairwise_cons.mp ordered
        have tx := ht x ((List.mem_cons.mp (pool x (by simp))).resolve_left eq)
        right
        refine ih ts (x :: xs) ord (List.pairwise_cons.mpr ⟨h,hs⟩) ?_
          (by simp only [List.length_cons]; omega)
        intro y hy
        refine (List.mem_cons.mp (pool y hy)).resolve_left ?_
        rcases List.mem_cons.mp hy with rfl|hy
        · exact eq
        exact ne_of_gt (tx.trans_le (h y hy))

theorem small_mem {J : List ℕ} {d : ℕ}
    (sorted : J.Pairwise (· ≤ ·)) (pool : ∀ x ∈ J, x ∈ [1,2,4,8,16,32])
    (pos : 0 < J.length) (le : J.length ≤ d)
    (fits : ∀ p ∈ runs J, p.2 ≤ W p.1) :
    (J,(onto J d).toNat) ∈ small d := by
  rw [small,if_neg (by omega),List.mem_flatMap]
  refine ⟨J.length - 1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel pos,List.mem_map]
  refine ⟨J,List.mem_filter.mpr ⟨?_,List.all_eq_true.mpr ?_⟩,rfl⟩
  · exact enumerate _ _ _ (by decide) sorted pool (by omega)
  exact fun p hp => decide_eq_true (fits p hp)

#print axioms small_mem
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
