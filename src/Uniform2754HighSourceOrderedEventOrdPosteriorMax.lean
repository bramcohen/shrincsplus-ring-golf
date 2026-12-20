import Uniform2754HighSourceOrderedEventOrdPosteriorTree

/-! Maximize a terminal price over histories ending in a specified state, assigning zero to other states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

variable (rate : (Bucket q → Prop) → ℚ) (dest : X)

def terminalMax : ℕ → X → (Bucket q → Prop) → ℚ
  | 0, z, E => if z = dest then rate E else 0
  | i+1, z, E => univ.sup' ⟨z, mem_univ _⟩ fun w =>
      terminalMax i w (advance k x D i z E w)

theorem max_at {n i : ℕ} {start z : X} {E : Bucket q → Prop}
    (h : Reach k x D n start i z E) :
    terminalMax k x D rate dest i z E ≤
      terminalMax k x D rate dest n start (fun _ => True) := by
  induction h with
  | initial => exact le_rfl
  | @step i z E h w ih =>
    apply le_trans _ ih
    conv_rhs => rw [terminalMax]
    exact le_sup' (fun y => terminalMax k x D rate dest i y (advance k x D i z E y))
      (mem_univ w)

theorem terminal_le {n : ℕ} {start : X} {E : Bucket q → Prop}
    (h : Reach k x D n start 0 dest E) :
    rate E ≤ terminalMax k x D rate dest n start (fun _ => True) := by
  have ht := max_at k x D rate dest h
  rw [terminalMax,if_pos rfl] at ht
  exact ht

#print axioms terminal_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
