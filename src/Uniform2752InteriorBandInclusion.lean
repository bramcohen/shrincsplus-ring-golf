import Uniform2752InteriorBandWords

/-! Inclusion-exclusion for the mass of words of exact support.
For a fixed word, sum the signs of subsets containing its support. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} (w : X → ℕ) (d : ℕ) (S : Finset X)

theorem cancel {J : Finset X} (sub : J ⊆ S) :
    (∑ A ∈ S.powerset.filter (fun A => J ⊆ A), (-1 : ℤ)^(S.card - A.card)) =
      if J = S then 1 else 0 := by
  have eq : S \ J = ∅ ↔ J = S := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subset.antisymm sub h,fun h => h.symm.subset⟩
  simp only [← eq]
  rw [← sum_powerset_neg_one_pow_card]
  refine sum_bij' (fun A _ => S \ A) (fun B _ => S \ B) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    exact mem_powerset.mpr (sdiff_subset_sdiff (Subset.refl _) (mem_filter.mp ha).2)
  · intro B hb
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,fun x hx =>
      mem_sdiff.mpr ⟨sub hx,fun h => ?_⟩⟩
    exact (mem_sdiff.mp (mem_powerset.mp hb h)).2 hx
  · intro A ha
    have h := mem_powerset.mp (mem_filter.mp ha).1
    ext x
    simp only [mem_sdiff]
    exact ⟨fun e => by by_contra n; exact e.2 ⟨e.1,n⟩,fun e => ⟨h e,fun n => n.2 e⟩⟩
  · intro B hb
    have h := (mem_powerset.mp hb).trans sdiff_subset
    ext x
    simp only [mem_sdiff]
    exact ⟨fun e => by by_contra n; exact e.2 ⟨e.1,n⟩,fun e => ⟨h e,fun n => n.2 e⟩⟩
  intro A ha
  rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp ha).1)]

theorem inclusion :
    (mass w d S : ℤ) =
      ∑ A ∈ S.powerset, (-1 : ℤ)^(S.card - A.card) * ((∑ x ∈ A, w x : ℕ) : ℤ)^d := by
  have part (A : Finset X) (ha : A ∈ S.powerset) :
      ((∑ x ∈ A, w x : ℕ) : ℤ)^d =
        ∑ f ∈ words d S, if used f ⊆ A then (↑(∏ i, w (f i) : ℕ) : ℤ) else 0 := by
    have e : words d A = (words d S).filter (fun f => used f ⊆ A) := by
      ext f
      rw [mem_filter,mem,mem]
      exact ⟨fun h => ⟨h.trans (mem_powerset.mp ha),h⟩,And.right⟩
    rw [← Nat.cast_pow,expand,e,Nat.cast_sum,sum_filter]
  rw [sum_congr (s₁ := S.powerset) rfl (fun A ha =>
    congrArg (fun x : ℤ => (-1 : ℤ)^(S.card - A.card) * x) (part A ha))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm,mass,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun f hf => ?_
  rw [← sum_filter,← sum_mul,cancel S ((mem d S).mp hf)]
  simp [ite_mul]

#print axioms inclusion
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
