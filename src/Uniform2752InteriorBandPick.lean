import Mathlib

/-! Select a count that the large-weight loop really visits.
Stop when the weight suffices or all slots are filled. Otherwise
every occupied site in this class has been selected. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset
set_option autoImplicit false

theorem pick_count (left w places size : ℕ) :
    ∃ n ≤ min size places, (∀ j < n, j*w < left) ∧
      (left ≤ n*w ∨ n = places ∨ n = size) := by
  by_cases h : ∃ n, n ≤ min size places ∧ left ≤ n*w
  · refine ⟨Nat.find h,(Nat.find_spec h).1,?_,Or.inl (Nat.find_spec h).2⟩
    intro j hj
    exact lt_of_not_ge fun le => Nat.find_min h hj
      ⟨hj.le.trans (Nat.find_spec h).1,le⟩
  refine ⟨min size places,le_rfl,fun j hj => lt_of_not_ge fun le => h ⟨j,hj.le,le⟩,?_⟩
  omega

theorem pick_class {X : Type} (S : Finset X) (v : X → ℕ)
    (left w places : ℕ) (enough : left ≤ ∑ x ∈ S, v x) :
    let A := S.filter fun x => v x = w
    let R := S.filter fun x => v x ≠ w
    ∃ B ⊆ A, B.card ≤ places ∧ (∀ j < B.card, j*w < left) ∧
      (left ≤ B.card*w ∨ B.card = places ∨ left - B.card*w ≤ ∑ x ∈ R, v x) := by
  intro A R
  obtain ⟨n,le,early,stop⟩ := pick_count left w places A.card
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq (le_min_iff.mp le).1
  refine ⟨B,sub,?_⟩
  rw [size]
  refine ⟨(le_min_iff.mp le).2,early,stop.imp_right (Or.imp_right ?_)⟩
  intro full
  have eq : (∑ x ∈ A, v x) = n*w := by
    rw [full]
    exact (sum_congr rfl (fun x hx => (mem_filter.mp hx).2)).trans
      (by rw [sum_const,smul_eq_mul])
  have h : (∑ x ∈ A, v x) + (∑ x ∈ R, v x) = ∑ x ∈ S, v x :=
    sum_filter_add_sum_filter_not S (fun x => v x = w) v
  omega

#print axioms pick_class
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
