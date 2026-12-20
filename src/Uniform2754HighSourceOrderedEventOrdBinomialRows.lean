import Uniform2754HighSourceOrderedEventOrdRankMixPower
import Uniform2754HighSourceOrderedEventOrdRankMixTable
import Uniform2754HighSourceOrderedEventOrdBinomialSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem mean_vanish (rs : List (RankRow α)) (n : ℕ) (hn : rs.length < n) :
    meanCounts k a p S rs n = 0 := by
  rw [←mix_counts]
  apply Eq.trans _ (mix_zero rs)
  apply mix_length
  intro xs he
  exact counts_vanish k a p S xs n (by omega)

def rowWeight (r : RankRow α) (m : ℕ) :=
  binWeight (meanTerm k a p S r false) (meanTerm k a p S r true) m

def rowPay (rs : List (RankRow α)) := countPay rs.length (meanCounts k a p S rs)

theorem rowPay_cons (r : RankRow α) (rs : List (RankRow α)) (F : ℕ → ℚ) :
    rowPay k a p S (r :: rs) F =
      meanTerm k a p S r false * rowPay k a p S rs F +
        meanTerm k a p S r true * rowPay k a p S rs (fun j => F (1+j)) := by
  unfold rowPay
  rw [List.length_cons]
  apply countPay_step
  · exact mean_vanish k a p S rs _ (Nat.lt_succ_self _)
  intro j _
  rw [meanCounts]

#print axioms rowPay_cons
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
