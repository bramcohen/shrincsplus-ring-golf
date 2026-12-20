import Uniform2754HighSourceOrderedEventOrdWinAverage
import Uniform2754HighSourceOrderedEventOrdBinomialRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

def winFactor (w : Days → ℚ) (c : Bool) (z : ℚ) :=
  winValue k a p S z w 4 ∅ c

def winWeight (w : Days → ℚ) (c : Bool) (m : ℕ) :=
  let f := winFactor k a p S w c
  binWeight (f 0) (f 1 - f 0) m

theorem win_weight (r : RankRow α) (c : Bool) (h : ∀ u, (r.choice u).companion = c)
    (m : ℕ) : rowWeight k a p S r m = winWeight k a p S (lossTable r) c m := by
  dsimp only [winWeight,winFactor]
  rw [←win_factor k a p S 0 r c h,←win_factor k a p S 1 r c h]
  simp [meanFactor,rowWeight]

#print axioms win_weight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
