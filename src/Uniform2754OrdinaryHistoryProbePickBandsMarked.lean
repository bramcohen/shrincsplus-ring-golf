import Uniform2754OrdinaryHistoryProbePickBandsTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def marked (w : ℕ) (g : H → Status) := univ.filter (tagged g w 2)

theorem present (h : Well b g) (a : ℕ) : (marked a g).card ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy =>
    h.marks _ _ (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem submarked (g : H → Status) (w : ℕ) : marked w g ⊆ released w g := by
  intro j hj
  obtain ⟨t,e⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,t,2,true,e⟩

theorem markStays (g : H → Status) (r : H → Run) {w : ℕ} (early : w < b) :
    marked w (moved b g r) = marked w g \ entered g r := by
  ext j
  rw [mem_sdiff]
  constructor
  · intro h
    have old := oldMark (b:=b) early.ne ((mem_filter.mp h).2)
    have z := submarked _ _ h
    rw [retained _ early] at z
    exact ⟨mem_filter.mpr ⟨mem_univ _,old⟩,(mem_sdiff.mp z).2⟩
  rintro ⟨hj,no⟩
  obtain ⟨t,e⟩ := (mem_filter.mp hj).2
  have off : r j = .dark := Classical.byContradiction fun h =>
    no (mem_filter.mpr ⟨mem_univ _,by rw [e];rfl,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,t,(movedOff j off).trans e⟩

theorem markNew (h : Well b g) (r : H → Run) (j : H) :
    j ∈ marked b (moved b g r) ↔ Paired.two (Choice.plain ∘ r) j := by
  constructor
  · intro p
    have a := (newMark h.ready (mem_filter.mp p).2).2
    exact a.resolve_left fun x => Paired.plainSmall _ x.1
  intro p
  have tag := Paired.isTwo _ _ p
  have charge : defer (Choice.plain ∘ r) j = true := decide_eq_true (Or.inr p)
  have eq : ∃ i,r j = .send i := by
    simp only [Function.comp_apply,Choice.radius] at tag
    cases hr : r j <;> simp [hr,Run.wide] at tag ⊢
  obtain ⟨i,e⟩ := eq
  refine mem_filter.mpr ⟨mem_univ _,((Choice.plain ∘ r) j).shape.finalBit-1,?_⟩
  unfold moved afterwards Status.after
  rw [tag,charge]
  by_cases ix : 3 = i <;> simp [Function.comp_apply,e,Choice.shape,Run.atSlot,Event.live,ix]

theorem markCount (h : Well b g) (r : H → Run) :
    (marked b (moved b g r)).card = if Paired.has (Choice.plain ∘ r) 2 then 1 else 0 := by
  split
  · rename_i e
    have eq : marked b (moved b g r) = {e.choose} := by
      ext j
      rw [markNew h,mem_singleton]
      exact ⟨fun p => uniqueTwo _ _ _ p ⟨e,rfl⟩,fun p => ⟨e,p.symm⟩⟩
    rw [eq,card_singleton]
  rename_i e
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun j hj => e ⟨j,isTwo _ j ((markNew h r j).mp hj)⟩

#print axioms markStays
#print axioms markCount
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
