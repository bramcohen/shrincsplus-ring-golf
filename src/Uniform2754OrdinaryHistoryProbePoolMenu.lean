import Uniform2754OrdinaryHistoryProbePoolRepresentatives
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


local instance menuProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

theorem laterStack (w : Path) (t n : ℕ) {q : Probe} (h : q ∈ stack w t n) :
    ∃ s ys,q = Probe.later s ys ∧ t ≤ s ∧ s < t+n := by
  induction n generalizing t with
  | zero => simp [stack] at h
  | succ n ih =>
    rw [stack,mem_union] at h
    rcases h with h|h
    · obtain ⟨ys,_,rfl⟩ := mem_image.mp h
      exact ⟨_,_,rfl,le_rfl,by omega⟩
    obtain ⟨s,ys,rfl,l,r⟩ := ih _ h
    exact ⟨_,_,rfl,by omega,by omega⟩

theorem noLater (s : ℕ) (ys : List Bool) : Probe.later s ys ∉ guardSet := by
  simp [guardSet]

theorem menuEq (w : Path) : twoMenu w = stack w 36 4 ∪ (stack w 40 4 ∪ guardSet) := by
  rw [allTests,union_comm guardSet,←union_assoc]
  congr 1
  exact (show stack w 36 (4+4) = _ from by
    have h (t n : ℕ) : stack w t (n+4) = stack w t n ∪ stack w (t+n) 4 := by
      induction n generalizing t with
      | zero => simp [stack]
      | succ n ih =>
        rw [show n+1+4=n+4+1 by omega,stack,ih,←union_assoc,
          show t+1+n=t+(n+1) by omega]
        rfl
    exact h _ _)

theorem stacksAway (w : Path) : Disjoint (stack w 36 4) (stack w 40 4 ∪ guardSet) := by
  rw [disjoint_left]
  intro q y z
  obtain ⟨i,ys,rfl,_,hi⟩ := laterStack _ _ _ y
  have h := (mem_union.mp z).resolve_right (noLater i ys)
  have lo := ((stackIff _ _ _ _ _).mp h).1
  omega

theorem guardAway (w : Path) : Disjoint (stack w 40 4) guardSet := by
  rw [disjoint_left]
  intro q y
  obtain ⟨i,ys,rfl,_⟩ := laterStack _ _ _ y
  exact noLater i ys

#print axioms menuEq
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
