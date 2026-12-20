import Uniform2754HighSourceOrderedEventOrdGuardPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)

def outer (a b : End) := GuardR a b ∨ GuardX a b (!b.u)

theorem outer_same {a b : End} (h : a.x = b.x) :
    outer a b ↔ GuardR a b := by
  refine ⟨?_,Or.inl⟩
  rintro (hr|hx)
  · exact hr
  by_cases he : a.u = b.u
  · have hm : a.mid = b.mid := by simp only [End.mid,h,he]
    have hp : Pair a.mid b.leaf := by rw [hm]; exact pair_self _ _
    exact False.elim (outside a.mid b.x b.u b.v hx hp)
  apply Or.inl
  have hu : a.u = !b.u := by cases hu : a.u <;> cases hv : b.u <;> simp_all
  simp only [End.mid,End.opp,h,hu]

theorem outer_notS {a b : End} (h : a.x ≠ b.x) (hr : outer a b) : ¬ GuardS a b := by
  intro hs
  rcases hr with hr|hr
  · exact guard_R_S_excl a b h ⟨hr,hs⟩
  exact outside a.mid b.x b.u (!b.v) hr (guardS_pair hs)

theorem outer_notT {a b : End} (h : a.x ≠ b.x) (hr : outer a b) : ¬ GuardT a b := by
  intro ht
  rcases hr with hr|hr
  · exact guard_R_T_excl a b h ⟨hr,ht⟩
  exact outside a.mid b.x b.u b.v hr (guardT_pair ht)

theorem guard_both {a b : End} (hs : GuardS a b) (ht : GuardT a b) : a.mid = b.mid :=
  two_children a.mid b.mid b.v (guardT_pair ht) (guardS_pair hs)

theorem outer_parent {a b : End} (hr : outer a b) :
    Pair a.x b.opp ∨ (a.mid ≠ b.opp ∧ Pair a.mid (step b.opp (!b.u))) := by
  rcases hr with (h|⟨h,_⟩)|h
  · left; rw [←h]; exact pair_self _ _
  · left; rw [←h]; exact pair_self _ _
  by_cases he : a.mid = b.opp
  · left; rw [←he]; exact pair_self _ _
  exact Or.inr ⟨he,h⟩

#print axioms outer_parent
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
