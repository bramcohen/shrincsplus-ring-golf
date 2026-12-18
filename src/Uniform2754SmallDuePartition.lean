import Uniform2754SmallDueBinomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty
open Finset Repair.Length.Minimal
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {I V : Type} [DecidableEq I] [AddCommMonoid V]

theorem splitExists (w : I → ℚ) (z : I → V) (S : Finset I) :
    ∃ bs : List (Band V),Split w z S bs ∧ bs.length ≤ (S.image (fun i => (w i,z i))).card := by
  classical
  let key := fun i => (w i,z i)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · subst S
      exact ⟨[],.empty,Nat.zero_le _⟩
    let A := S.filter fun i => key i = key x
    let B := S \ A
    have ha : A ⊆ S := filter_subset _ _
    have hb : B ⊆ S := sdiff_subset
    have xx : x ∈ A := mem_filter.mpr ⟨hx,rfl⟩
    have sm : B ⊂ S := ⟨hb,fun e => (mem_sdiff.mp (e hx)).2 xx⟩
    obtain ⟨bs,p,len⟩ := ih B sm
    have de : Disjoint A B := disjoint_left.mpr (fun _ m n => (mem_sdiff.mp n).2 m)
    have eq : A ∪ B = S := union_sdiff_of_subset ha
    have sub : B.image key ⊂ S.image key := by
      refine ⟨image_mono key hb,fun rev => ?_⟩
      obtain ⟨j,m,h⟩ := mem_image.mp (rev (mem_image_of_mem key hx))
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨hb m,h⟩)
    refine ⟨(A.card,w x,z x)::bs,?_,?_⟩
    · rw [←eq]
      refine Split.more de ?_ p
      intro i hi
      exact Prod.mk.inj (show (w i,z i)=(w x,z x) from (mem_filter.mp hi).2)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt len (card_lt_card sub))

#print axioms splitExists
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty
