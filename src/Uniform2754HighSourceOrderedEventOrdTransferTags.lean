import Uniform2754HighSourceOrderedEventOrdTransferLayer

/-! Distinct marks select the visible row exactly. Repeated marks
vanish under disjoint subset convolution. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
open ForestJoint ForestMass PinFlow

def tags (S : Finset Pin) : PinFlow Pin := ∏ p ∈ S, PinFlow.X p

theorem tags_coeff (S A : Finset Pin) (g : PinFlow Pin) :
    (tags S * g).coeff A = if S ⊆ A then g.coeff (A \ S) else 0 := by
  unfold tags
  induction S using Finset.induction_on generalizing A with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,mul_assoc,X_mul_coeff,ih]
    have eq : A.erase p \ S = A \ insert p S := by
      ext q
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto
    have sub : S ⊆ A.erase p ↔ S ⊆ A := by
      refine ⟨fun h => h.trans (erase_subset _ _),fun h q hq => ?_⟩
      exact mem_erase.mpr ⟨by rintro rfl; exact hp hq,h hq⟩
    by_cases h : p ∈ A <;> simp [h,eq,sub,insert_subset_iff]

theorem repeat_tag {p : Pin} {S : Finset Pin} (hp : p ∈ S) :
    PinFlow.X p * tags S = 0 := by
  apply PinFlow.ext
  funext A
  rw [X_mul_coeff,zero_coeff]
  split
  · rw [← mul_one (tags S),tags_coeff,if_neg]
    exact fun h => notMem_erase _ _ (h hp)
  · rfl

theorem read_tags (t : ℕ) (S T U : Finset Pin) (g : PinFlow Pin)
    (hs : ∀ p ∈ S, p.1 = t) (ht : ∀ p ∈ T, p.1 = t)
    (hu : ∀ p ∈ U, t < p.1) (hg : ∀ p ∈ T, Avoids p g) :
    (tags S * g).coeff (T ∪ U) = if T = S then g.coeff U else 0 := by
  rw [tags_coeff]
  have sub : S ⊆ T ∪ U ↔ S ⊆ T := by
    refine ⟨fun h p hp => (mem_union.mp (h hp)).resolve_right ?_,fun h => h.trans subset_union_left⟩
    exact fun hm => (hu p hm).ne (hs p hp).symm
  simp only [sub]
  by_cases he : T = S
  · subst S
    have eq : (T ∪ U) \ T = U := by
      ext p
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h =>
        ⟨Or.inr h,fun hm => (hu p h).ne (ht p hm).symm⟩⟩
    simp [eq]
  rw [if_neg he]
  split
  next h =>
    obtain ⟨p,hp,hn⟩ := not_subset.mp (show ¬ T ⊆ S from fun h' => he (Subset.antisymm h' h))
    exact hg p hp _ (mem_sdiff.mpr ⟨mem_union_left _ hp,hn⟩)
  · rfl

#print axioms read_tags
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
