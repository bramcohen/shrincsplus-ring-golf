import Uniform2754HighSourceOrderedEventOrdDrawScale
import Uniform2754HighSourceOrderedEventOrdWinBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11)

def representative (c : Bool) : Helper where
  rank := fun _ => True
  keep := fun _ => True
  pattern := fun _ => false
  companion := c

def commonRow (c : Bool) := uniformRow x b (representative c)

theorem common_book (c : Bool) :
    BookRow (wordDigits b) (readWord b x) (commonRow x b c) c where
  start _ := rfl
  mass _ := rfl
  compare u d := by
    change decide (Event.digits x (4*b.val + d.val) ≤ wordDigits b u d) = _
    rw [read_digit]

variable (p : Phase) (S : Res)

theorem common_term (i : Helper) (c : Bool) :
    meanTerm k (4*b.val) p S (uniformRow x b i) c =
      meanTerm k (4*b.val) p S (commonRow x b i.companion) c := rfl

theorem common_counts (xs : List Helper) (j : ℕ) :
    meanCounts k (4*b.val) p S (xs.map (uniformRow x b)) j =
      meanCounts k (4*b.val) p S ((xs.map Helper.companion).map (commonRow x b)) j := by
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,meanCounts,common_term,ih]

#print axioms common_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
