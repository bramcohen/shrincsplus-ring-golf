import Uniform2754HighSourceOrderedEventOrdDrawWord
import Uniform2754HighSourceOrderedEventOrdRankMixHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (b : Fin 11) (x : Ticket) (i : Helper)

def wordChoice (u : WordIndex b) : Helper where
  rank y := i.rank y ∧ readWord b y = u
  keep y := i.keep y ∧ readWord b y = u
  pattern d := decide (Event.digits x (4*b.val+d.val) ≤ wordDigits b u d)
  companion := i.companion

/-- One summand per word. Its probability will be supplied by withHistory. -/
def wordRow : RankRow (WordIndex b) where
  choice := wordChoice b x i
  mass _ := 1

structure Ready (k : Fin 3) : Prop where
  rank : ranksOnly i.rank
  history : logEvent k x i.rank i.keep (4*b.val)
  start : ∀ y, i.keep y → decide (onS k x y (4*b.val)) = i.companion

theorem ready_row (k : Fin 3) (h : Ready b x i k) :
    fitsRow k x (4*b.val) (wordRow b x i) := by
  intro u
  refine ⟨zero_le_one,?_,?_,?_,?_⟩
  · intro y z hy
    simp only [wordRow,wordChoice,h.rank y z hy,readWord,hy]
  · intro y hy d
    change i.rank y ∧ readWord b y = u at hy
    simp only [wordRow,wordChoice,read_digit,hy.2]
  · constructor
    · exact fun y hy => ⟨h.history.1 y hy.1,hy.2⟩
    intro z hz y hy
    exact ⟨h.history.2 z hz.1 y ⟨hy.1.1,hy.2⟩,hy.1.2⟩
  exact fun y hy => h.start y hy.1

#print axioms ready_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
