import Uniform2754HighSourceOrderedEventOrdMarkerRoll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

def move (d : Fin 4) (f : Value) : Value := fun x n => f (paid d x) n
def extra (f : Value) : Value := fun x n => f x (n+1)

theorem paid_swap (d e : Fin 4) (x : Res) :
    paid d (paid e x) = paid e (paid d x) := by
  funext i
  unfold paid
  split_ifs <;> rfl

theorem roll_move (R : Schedule) (d : Fin 4) (f : Value) (ds : List (Fin 4)) (s : State) :
    roll R (move d f) ds s = move d (roll R f ds s) := by
  induction ds generalizing s with
  | nil => cases s <;> rfl
  | cons e ds ih =>
    funext x n
    cases s <;> simp only [roll,tick,ih,move,paid_swap d e]

theorem roll_extra (R : Schedule) (f : Value) (ds : List (Fin 4)) (s : State) :
    roll R (extra f) ds s = extra (roll R f ds s) := by
  induction ds generalizing s with
  | nil => cases s <;> rfl
  | cons e ds ih =>
    funext x n
    cases s <;> simp only [roll,tick,ih,extra]

#print axioms roll_move
#print axioms roll_extra
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
