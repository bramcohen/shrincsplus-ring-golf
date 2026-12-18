import Uniform2754ChainRepairGapRaisedPieces
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def grades (a : Shape) (K : ℕ) (M : ℕ → ℚ) (b : ℕ) :=
  ∑ s∈a.marks.toFinset.powerset,
    ((∏ z∈s,GapEdges.aliasFee z)*(∏ z∈a.marks.toFinset\s,GapEdges.edge z)) *
      (if K ≤ (a.marks.toFinset\s).card+b then M ((a.marks.toFinset\s).card+b) else 0)

theorem portionBound {a : Shape} (same : agrees S L a) (K : ℕ)
    (M : ℕ → ℚ) (nn : ∀ h,0 ≤ M h) (b : ℕ) :
    portion (groups S L) K M b ≤ grades a K M b := by
  let D := S.image (fun t => (L t).listed)
  have good : ∀ ys∈D,Regular ys := by
    intro ys u
    obtain ⟨t,_,rfl⟩ := mem_image.mp u
    exact GapEdges.plan (L t).d
  have share : ∀ ys∈D,ys.map forget=a.marks := by
    intro ys u
    obtain ⟨t,ht,rfl⟩ := mem_image.mp u
    exact (same _ ht).2.2.2
  let c := GapEdges.layout D a.marks good share 1 zero_le_one
  have sub : (groups S L).image c.seen ⊆ a.marks.toFinset.powerset := by
    intro z h
    obtain ⟨u,m,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (c.used u m)
  unfold grades
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_image (show Set.InjOn c.seen (groups S L:Set Pattern) from c.unique)]
    refine sum_le_sum fun u hu => ?_
    have mem := (rep (S:=D) hu).1
    have eq : (a.marks.toFinset\c.seen u).card=u.degree := by
      change (a.marks.toFinset\GapEdges.seen (GapEdges.representative D u)).card=u.degree
      rw [←share _ mem,←(good _ mem).firsts,card_image_of_injOn (good _ mem).headInj]
      exact congrArg Pattern.degree (rep (S:=D) hu).2
    rw [eq]
    split
    · have h := c.costs u hu
      simp only [c,GapEdges.layout,one_pow,mul_one,one_mul] at h
      exact mul_le_mul_of_nonneg_right h (nn _)
    rw [mul_zero]
  intro t _ _
  refine mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => GapEdges.aliasNN _)
    (prod_nonneg fun z _ => le_trans (by norm_num) (GapEdges.edgePos z))) ?_
  split
  · exact nn _
  exact le_rfl
#print axioms portionBound
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

