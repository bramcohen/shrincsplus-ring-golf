import Uniform2754OrdinaryHistoryProbePickBandsTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def marks (b a : ℕ) (g : H → Status) :=
  if a ≤ b then marked (b-a) g else ∅

theorem within (b a : ℕ) (g : H → Status) : marks b a g ⊆ layer b a g := by
  unfold marks layer
  split
  · exact submarked ..
  exact Subset.rfl

theorem boundMarks (h : Well b g) (a : ℕ) : (marks b a g).card ≤ 1 := by
  unfold marks
  split
  · exact present h _
  simp

structure Marked where
  base : Counts
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq

def detail (b : ℕ) (g : H → Status) : Marked :=
  ⟨state b g,(marks b 1 g).card,(marks b 2 g).card,(marks b 3 g).card⟩

def Marked.step (s : Marked) (j n t hits tag : ℕ) : Marked :=
  ⟨s.base.advance j n t,tag,s.one,s.two-hits⟩

def sent (r : H → Run) : ℕ := if Paired.has (Choice.plain ∘ r) 2 then 1 else 0

def hits (b : ℕ) (g : H → Status) (r : H → Run) := (entered g r ∩ marks b 2 g).card

theorem nextMarks (h : Well b g) (mem : r ∈ Wide.available u b g)
    (ix : Fin 11) (e : ix.val=b) (m : Mask) (ok : transition g u ix m r ≠ 0) :
    detail (b+1) (moved b g r) =
      (detail b g).step (live (moved b g r)).card (activations g r) (late b g r)
        (hits b g r) (sent r) := by
  have first : (marks (b+1) 1 (moved b g r)).card = sent r := by
    rw [marks,if_pos (by omega : 1 ≤ b+1),Nat.add_sub_cancel]
    exact markCount h r
  have second : marks (b+1) 2 (moved b g r) = marks b 1 g := by
    by_cases a : 1 ≤ b
    · rw [marks,marks,if_pos (by omega),if_pos a,show b+1-2=b-1 by omega,
        markStays g r (by omega)]
      have eq := lastRetained h ix e m ok (b-1) (by omega)
      rw [retained _ (by omega)] at eq
      refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun j hj z => ?_)
      have sub := submarked _ _ hj
      exact (mem_sdiff.mp (show j ∈ released (b-1) g \ entered g r by rw [eq];exact sub)).2 z
    rw [marks,marks,if_neg (by omega),if_neg a]
  have third : marks (b+1) 3 (moved b g r) = marks b 2 g \ entered g r := by
    by_cases a : 2 ≤ b
    · rw [marks,marks,if_pos (by omega),if_pos a,show b+1-3=b-2 by omega]
      exact markStays _ _ (by omega)
    rw [marks,marks,if_neg (by omega),if_neg a,empty_sdiff]
  simp only [detail,Marked.step,hits,first,second,third,card_sdiff,updated h mem ix e m ok]

#print axioms nextMarks
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
