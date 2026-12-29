import Uniform2752InteriorBandLongMass

/-! Canonical finite bounds for the long payment rows. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveBinsRef (keyIn maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false

def domain (q i : ℕ) : Finset GroupKey :=
  (Icc i q ×ˢ range 3 ×ˢ range 21).filter fun k => keyIn k.1 k.2.1 = true

theorem key_ok {q i : ℕ} {k : GroupKey} (hk : k ∈ domain q i) :
    i ≤ k.1 ∧ keyIn k.1 k.2.1 = true :=
  ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp hk).1).1).1,(mem_filter.mp hk).2⟩

theorem group_eq {i : ℕ} {R S : Finset Arc} (r : Remains i S R) :
    groupOf i R = (S.card,endsOf S,col S) := by
  rw [groupOf,r.size,r.edge,r.column]

theorem group_mem {i q : ℕ} {R S : Finset Arc} (r : Remains i S R)
    (v : Valid S) (size : S.card ≤ q) (skip : ¬ (S.card = 3 ∧ (missing S).card = 0)) :
    groupOf i R ∈ domain q i ∧
    (missing S).card ≤ maxGap (groupOf i R).1 (groupOf i R).2.1 := by
  rw [group_eq r]
  obtain ⟨key,gap⟩ := key_range (gap_mem v skip)
  have two : endsOf S < 3 := by
    unfold endsOf Uniform2752InteriorBandSieveBinsRef.eta
    split_ifs <;> decide
  have le : i ≤ S.card := by have := r.size; omega
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le,size⟩,
    mem_product.mpr ⟨mem_range.mpr two,mem_range.mpr (col_bound v.1 v.2.1)⟩⟩,key⟩,gap⟩

#print axioms group_mem
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
