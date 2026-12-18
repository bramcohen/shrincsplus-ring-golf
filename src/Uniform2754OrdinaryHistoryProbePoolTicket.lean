import Uniform2754OrdinaryHistoryProbePoolMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance splitProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (w : Path) {D E B : Finset Probe}
def combined (D E B : Finset Probe) : Rim.Key :=
  let x := Rim.half w 36 (fun _ => 0) D
  (Rim.join x (Rim.half w 40 x.last E),B)

theorem ticketEq (d : D ⊆ stack w 36 4) (e : E ⊆ stack w 40 4) (b : B ⊆ guardSet) :
    Rim.ticket w (D ∪ (E ∪ B))=combined w D E B := by
  have before : D ⊆ Rim.before (twoMenu w) 40 := by
    intro q g
    refine mem_filter.mpr ⟨by rw [menuEq];exact mem_union_left _ (d g),?_⟩
    obtain ⟨i,ys,rfl,_,r⟩ := laterStack _ _ _ (d g)
    simp only [Rim.future]
    omega
  have after : E ∪ B ⊆ Rim.after (twoMenu w) 40 := by
    intro q g
    refine mem_filter.mpr ⟨by rw [menuEq];exact mem_union_right _ (union_subset_union e b g),?_⟩
    rcases mem_union.mp g with a|a
    · obtain ⟨i,ys,rfl,l,_⟩ := laterStack _ _ _ (e a)
      exact l
    obtain ⟨i,_,rfl⟩ := mem_image.mp (b a)
    trivial
  have last : Rim.final (E ∪ B)=B := by
    ext q
    rw [Rim.final,mem_inter,mem_union]
    constructor
    · rintro ⟨h,g⟩
      exact h.resolve_left fun k => disjoint_left.mp (guardAway w) (e k) g
    exact fun h => ⟨Or.inr h,b h⟩
  have same (V : Rim.Span) : Rim.half w 40 V (E ∪ B)=Rim.half w 40 V E := by
    apply Rim.same
    intro i _ _ ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_right fun g => noLater i ys (b g),Or.inl⟩
  rw [Rim.cut w before after,Rim.finish,last,same]
  rfl

theorem joined (g : Rim.Key → ℚ) :
    Rim.paired w (twoMenu w) g =
      ∑ D ∈ (stack w 36 4).powerset,(-1:ℚ)^D.card *
      ∑ E ∈ (stack w 40 4).powerset,(-1:ℚ)^E.card *
      ∑ B ∈ guardSet.powerset,(-1:ℚ)^B.card * g (combined w D E B) := by
  rw [←Rim.pairs,menuEq,parts _ _ (stacksAway w)]
  apply sum_congr rfl
  intro D d
  rw [parts _ _ (guardAway w)]
  apply congrArg ((-1:ℚ)^D.card * ·)
  apply sum_congr rfl
  intro E e
  apply congrArg ((-1:ℚ)^E.card * ·)
  apply sum_congr rfl
  intro B b
  rw [ticketEq w (mem_powerset.mp d) (mem_powerset.mp e) (mem_powerset.mp b)]

#print axioms joined
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
