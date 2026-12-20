import Alias29ContactsCuts
import Uniform2754HighSourceOrderedEventOrdGuardWords

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29.FastPairs (Cut excluded)

def cut (J : Finset (Fin 3)) (d e : Bool) : Cut :=
  ⟨(d && decide (2 ∈ J)) || (!d && e && decide (0 ∈ J)),
    !d && decide (2 ∈ J), !d && !e && decide (0 ∈ J),
    !d && !e && decide (1 ∈ J), !d && e && decide (1 ∈ J)⟩

theorem disjoint_three (S J : Finset (Fin 3)) :
    Disjoint S J ↔ (0 ∈ J → 0 ∉ S) ∧ (1 ∈ J → 1 ∉ S) ∧ (2 ∈ J → 2 ∉ S) := by
  rw [disjoint_left]
  constructor
  · intro h
    exact ⟨fun a b => h b a,fun a b => h b a,fun a b => h b a⟩
  rintro ⟨a,b,c⟩ i hi hj
  fin_cases i
  · exact a hj hi
  · exact b hj hi
  exact c hj hi

theorem disjoint_digits (x y : GuardWord) (J : Finset (Fin 3)) (d e : Bool) :
    Disjoint (digitsSet x y d e) J ↔ excluded (cut J d e) x y := by
  rw [disjoint_three]
  cases d <;> cases e <;> simp [digitsSet,excluded,cut] <;> grind

#print axioms disjoint_digits
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
