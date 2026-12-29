import Uniform2752InteriorBandEndsProfile
import Uniform2752InteriorBandSmallEnds

/-! The number of uncovered ends at depth nine is the number
of absent age tags. Deleting interior sites changes neither tag. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem ends {S : Finset Arc} (valid : S ⊆ arcs) :
    Small.eta ((Ico (0:ℤ) 512).filter fun z => z.toNat / 4 ∉ covered S) =
      (if tag far S = 0 then 1 else 0) + (if tag near S = 0 then 1 else 0) := by
  have l : 0 ∈ covered S ↔ ∃ x ∈ S, far x := by
    rw [covered,mem_biUnion]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    obtain ⟨a,_,lt⟩ := edge x (valid hx)
    rw [cells,mem_Ico,a]
    omega
  have r : 127 ∈ covered S ↔ ∃ x ∈ S, near x := by
    rw [covered,mem_biUnion]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    obtain ⟨_,a,lt⟩ := edge x (valid hx)
    have up : hi x ≤ 128 := min_le_left _ _
    rw [cells,mem_Ico,a]
    omega
  norm_num [Small.eta,zero,l,r,show (511:ℤ).toNat / 4 = 127 by decide]

theorem kept (f : Arc → Prop) (side : f = far ∨ f = near) (S : Finset Arc) :
    tag f (retained S) = tag f S := by
  have eq : (retained S).filter f = S.filter f := by
    ext x
    simp only [retained,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro hi
    rcases side with rfl|rfl
    · exact hi.2.1.ne' h.2
    exact hi.2.2.ne h.2
  rw [tag,eq,tag]

#print axioms ends
#print axioms kept
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
