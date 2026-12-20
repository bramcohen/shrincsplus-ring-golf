import Uniform2754HighSourceOrderedEventAtomLeaf
import Uniform2754HighSourceOrderedEventOrdExitRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)

theorem common_offset {p q r : Site} {i j : Bool}
    (h : step p i = q) (g : step p j = r) :
    (q.val : ZMod 2049) - r.val = ((i.toNat : ℤ) : ZMod 2049) - ((j.toNat : ℤ) : ZMod 2049) := by
  rw [←h,←g,step_cast,step_cast]
  ring

theorem two_children (p q : Site) (v : Bool) (a : Pair p (step q v))
    (b : Pair p (step q (!v))) : p = q := by
  obtain ⟨i,hi⟩ : ∃ i, step p i = step q v := by
    rcases a with h|h
    · exact ⟨_,h.symm⟩
    exact ⟨_,h.symm⟩
  obtain ⟨j,hj⟩ : ∃ j, step p j = step q (!v) := by
    rcases b with h|h
    · exact ⟨_,h.symm⟩
    exact ⟨_,h.symm⟩
  have h := common_offset hi hj
  rw [step_cast,step_cast,add_sub_add_left_eq_sub] at h
  have he : i = v := by
    cases i <;> cases j <;> cases v <;> revert h <;> decide
  subst i
  exact site_eq_of_two p q _ _ (lin1 hi) rfl

theorem outside (p q : Site) (u v : Bool)
    (a : Pair p (step (step q (!u)) (!u))) : ¬ Pair p (step (step q u) v) := by
  intro b
  obtain ⟨i,hi⟩ : ∃ i, step p i = step (step q (!u)) (!u) := by
    rcases a with h|h
    · exact ⟨_,h.symm⟩
    exact ⟨_,h.symm⟩
  obtain ⟨j,hj⟩ : ∃ j, step p j = step (step q u) v := by
    rcases b with h|h
    · exact ⟨_,h.symm⟩
    exact ⟨_,h.symm⟩
  have h := common_offset hi hj
  simp only [step_cast] at h
  have bad : 2 * (((!u).toNat : ℤ) : ZMod 2049) + (((!u).toNat : ℤ) : ZMod 2049) -
      (2 * ((u.toNat : ℤ) : ZMod 2049) + ((v.toNat : ℤ) : ZMod 2049)) =
        ((i.toNat : ℤ) : ZMod 2049) - ((j.toNat : ℤ) : ZMod 2049) := by linear_combination h
  cases i <;> cases j <;> cases u <;> cases v <;> revert bad <;> decide

theorem pair_self (p : Site) (u : Bool) : Pair p (step p u) := by
  cases u
  · exact Or.inl rfl
  exact Or.inr rfl

theorem guardS_pair {a b : End} (h : GuardS a b) : Pair a.mid b.sib := by
  rcases h with h | ⟨h,_⟩
  · rw [←h]
    exact pair_self _ _
  rw [←h]
  exact pair_self _ _

theorem guardT_pair {a b : End} (h : GuardT a b) : Pair a.mid b.leaf := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · rw [←h]
    exact pair_self _ _
  rw [←h]
  exact pair_self _ _

#print axioms outside
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
