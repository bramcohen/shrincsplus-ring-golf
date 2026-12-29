import Uniform2752InteriorBandAggRef

/-! The total endpoint premium in a physical group is at most
the reference aggregate divided by 91. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveBinsRef
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem paid_agg (m b g c : ℕ) (A : Finset (Finset Arc))
    (valid : ∀ S ∈ A, Valid S)
    (mem : ∀ S ∈ A, group m b g c (profile S)) :
    ∑ S ∈ A, Family.premium S ≤ (agg m b g c : ℚ) / 91 := by
  have ag := aggregate m b g c (A.image profile) (by
    intro v hv
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hv
    exact ⟨box (valid S hS),mem S hS⟩)
  let cost := fun v : Key => (fee v.a v.z : ℚ) / 91
  have eq : ∑ S ∈ A, Family.premium S = ∑ S ∈ A, cost (profile S) :=
    sum_congr rfl fun S hS => premium (valid S hS)
  rw [eq]
  refine (weighted A valid cost (fun _ _ => by unfold cost; positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (Nat.cast_le.mpr ag) (by norm_num))
  rw [Nat.cast_sum,Finset.sum_div]
  exact sum_congr rfl fun v _ => by simp only [cost,Nat.cast_mul,mul_div_assoc]

theorem key_range {m b g : ℕ} (mem : g ∈ gapList m b) :
    keyIn m b = true ∧ g ≤ maxGap m b := by
  have aux (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a ∧
      ∀ x ∈ xs, x ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨h,k⟩ := ih (max a y)
      refine ⟨(le_max_left _ _).trans h,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|e
      · exact (le_max_right _ _).trans h
      exact k x e
  refine ⟨?_,(aux _ 0).2 _ mem⟩
  unfold keyIn
  cases h : gapList m b
  · rw [h] at mem
    simp at mem
  rfl

#print axioms paid_agg
#print axioms key_range
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
