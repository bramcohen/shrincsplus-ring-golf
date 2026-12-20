import Uniform2754HighSourceOrderedEventOrdActualLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Table := ℕ → Res → Bool → ℚ

variable (k : Fin 3) (x : Ticket) (a : ℕ) (V : Table)

def dailyRate (t : ℕ) : ℚ := if Event.width k * 2^t ≤ 1024 then 0 else 1/2048

def board (d : ℕ) (y : Ticket) : Res := (hist k x a y d).1

def score (d : ℕ) (y : Ticket) : ℚ :=
  V d (board k x a d y) (decide (onS k x y (a+d)))

def nextValue (d : Fin 4) (m : Res) (b c : Bool) : ℚ :=
  V (d.val+1) (Function.update m d b) c

/-- The two comparisons are local to each off-site row. -/
structure Rows (pat : Pat) : Prop where
  hit : ∀ d m, nextValue V d m false false ≤ nextValue V d m true false
  entry : ∀ d m, nextValue V d m false false ≤ nextValue V d m false true
  away : ∀ (d : Fin 4) m,
    let f := dailyRate k (a+d.val)
    (1-3*f) * nextValue V d m false false + 2*f * nextValue V d m true false +
      f * nextValue V d m false true ≤ V d.val m false
  here : ∀ (d : Fin 4) m,
    (nextValue V d m true false + nextValue V d m (pat d) true)/2 ≤ V d.val m true

theorem score_next (d : Fin 4) (y : Ticket) :
    score k x a V (d.val+1) y = nextValue V d (board k x a d.val y)
      (decide (resolves k x y (a+d.val))) (decide (onS k x y (a+d.val+1))) := by
  unfold score board nextValue
  rw [hist_succ, ← Nat.add_assoc a d.val 1]

theorem board_eq {d : ℕ} {y z : Ticket} {H : Ticket → Prop}
    (h : sameLog k x H z (a+d) y) : board k x a d y = board k x a d z := by
  funext i
  change decide (i.val < d ∧ resolves k x y (a+i.val)) =
    decide (i.val < d ∧ resolves k x z (a+i.val))
  by_cases hi : i.val < d
  · simp only [h.2.1 (a+i.val) (by omega)]
  simp [hi]

theorem score_eq {d : ℕ} {y z : Ticket} {H : Ticket → Prop}
    (h : sameLog k x H z (a+d) y) : score k x a V d y = score k x a V d z := by
  simp only [score,board_eq k x a h,h.2.2 _ le_rfl]

#print axioms score_next
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
