import Uniform2754HighSourceOrbitRuns
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] (p : Tapes H)

def available (s : ℕ) := known p (s+1) ∪ univ.image (fun i => step (p.pos i s) (!(p.dir i s)))

theorem ordinary (s : ℕ) : known p (s+1) ⊆ available p s := subset_union_left

theorem cardinal {q : ℕ} (hq : Fintype.card H ≤ q) (s : ℕ) :
    (available p s).card ≤ (known p (s+1)).card + q := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  simpa using hq

theorem boundaries (A : Finset Site) :
    (exits A).card ≤ A.card ∧ (exits A).card + A.card ≤ 2049 := by
  refine ⟨(card_le_card sdiff_subset).trans card_image_le,?_⟩
  rw [←card_union_of_disjoint (show Disjoint (exits A) A from disjoint_sdiff_self_left)]
  exact (card_le_univ _).trans (Fintype.card_fin 2049).le

theorem nextStep (u : Site) : succSite (step u false) = step u true := by
  apply Fin.ext
  simp [step,succSite] <;> omega

theorem injStep : Function.Injective (fun u => step u true) := by
  intro u v e
  have m := childInjective (eqChild _ _ _ _ e)
  unfold Geometry.same at m
  exact Fin.ext (by omega)

theorem predecessor (s : ℕ) (hs : s < 46) :
    (known p s).card+(exits (available p s)).card ≤ (available p s).card := by
  let A := available p s
  have sub : (known p s).image (fun u => step u true) ⊆ A.image succSite ∩ A := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have j := (mem_filter.mp hu).2
    rw [show 46-s=46-(s+1)+1 by omega,Joined] at j
    have inc (b : Bool) : step u b ∈ A := by
      rcases j b with g|⟨i,g⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g⟩)
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,g⟩)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,inc false,nextStep _⟩,inc true⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ injStep] at h
  refine (Nat.add_le_add_right h (exits A).card).trans ?_
  rw [exits,add_comm,card_sdiff_add_card_inter]
  exact card_image_le
#print axioms predecessor
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
