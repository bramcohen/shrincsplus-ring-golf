import Uniform2754HighSourceOrderedEventOrdGuardPair
import Uniform2754HighSourceOrderedEventCompanion44

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)

theorem step_eq (s : Site) (i j : Bool) : step s i = step s j ↔ i = j :=
  ⟨stepChoice,congrArg _⟩

theorem second_eq (s : Site) (i j u v : Bool) :
    step (step s i) j = step (step s u) v ↔ i = u ∧ j = v := by
  constructor
  · intro h
    have hh := lin2 h
    rw [add_assoc,add_assoc (4 * (s.val : ZMod 2049)),add_right_inj] at hh
    cases i <;> cases j <;> cases u <;> cases v <;> revert hh <;> decide
  rintro ⟨rfl,rfl⟩
  rfl

def digitsSet (r s : GuardWord) (d e : Bool) : Finset (Fin 3) :=
  univ.filter fun i =>
    if i.val = 0 then d = false ∧ (e = true ∨ s.b ≤ r.b)
    else if i.val = 1 then d = false ∧
      ((e = false ∧ s.c ≤ r.c) ∨ (e = true ∧ r.b = 13 ∧ s.c = 0))
    else d = true ∨ s.a ≤ r.a

theorem digits_exact (a b : End) (h : a.x = b.x) :
    atomSetE a b = digitsSet a.word b.word (a.u ^^ b.u) (a.v ^^ b.v) := by
  ext i
  fin_cases i <;> simp only [atomSetE,digitsSet,mem_filter,mem_univ,true_and,
    GuardR,GuardS,GuardT,End.leaf,End.sib,End.mid,End.opp,h,step_eq,second_eq] <;>
    cases ha : a.u <;> cases hb : b.u <;> cases hc : a.v <;> cases hd : b.v <;> simp

#print axioms digits_exact
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
