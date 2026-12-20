import Uniform2754HighSourceOrderedEventOrdGuardOuter
import Uniform2754HighSourceOrderedEventCompanion44

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def relaxed (a b : End) : Finset (Fin 3) :=
  univ.filter (fun i => if i.val = 0 then GuardS a b else if i.val = 1 then GuardT a b
    else outer a b)

theorem companion_exact {a b : End} (h : a.x = b.x) : relaxed a b = atomSetE a b := by
  simp only [relaxed,atomSetE,outer_same h]

theorem cover_relaxed {I : Type} (a : I → End) (b : End) (h : Guard a b) :
    ∀ i, ∃ j, i ∈ relaxed (a j) b := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,h⟩ := h
  intro t
  fin_cases t
  · exact ⟨i,by simpa [relaxed] using hi⟩
  · exact ⟨j,by simpa [relaxed] using hj⟩
  rcases h with ⟨r,hr⟩|h
  · exact ⟨r,by simpa [relaxed] using show outer (a r) b from Or.inl hr⟩
  obtain ⟨r,hr⟩ := h (!b.u)
  exact ⟨r,by simpa [relaxed] using show outer (a r) b from Or.inr hr⟩

theorem outer_only {a b : End} (ho : a.x ≠ b.x) (hr : outer a b) : relaxed a b = {2} := by
  ext i
  fin_cases i <;> simp [relaxed,outer_notS ho hr,outer_notT ho hr,hr]

theorem away_atoms {a b : End} (ho : a.mid ≠ b.mid) (hne : relaxed a b ≠ ∅)
    (hr : ¬outer a b) :
    (GuardS a b ∧ relaxed a b = {0}) ∨ (GuardT a b ∧ relaxed a b = {1}) := by
  by_cases hs : GuardS a b
  · have ht : ¬ GuardT a b := fun h => ho (guard_both hs h)
    exact Or.inl ⟨hs,by ext i; fin_cases i <;> simp [relaxed,hs,ht,hr]⟩
  by_cases ht : GuardT a b
  · exact Or.inr ⟨ht,by ext i; fin_cases i <;> simp [relaxed,hs,ht,hr]⟩
  exfalso
  apply hne
  ext i
  fin_cases i <;> simp [relaxed,hs,ht,hr]

#print axioms cover_relaxed
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
