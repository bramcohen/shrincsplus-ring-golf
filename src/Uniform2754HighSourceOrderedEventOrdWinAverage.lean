import Uniform2754HighSourceOrderedEventOrdWinLoss
import Uniform2754HighSourceOrderedEventOrdRankMixPower

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (z : ℚ)

def lossTable (r : RankRow α) (T : Days) :=
  ∑ u, r.mass u * loses (r.choice u).pattern T

theorem win_average (r : RankRow α) (n : ℕ) (T : Days) (c : Bool) :
    winValue k a p S z (lossTable r) n T c =
      ∑ u, r.mass u * winValue k a p S z (loses (r.choice u).pattern) n T c := by
  induction n generalizing T c with
  | zero => simp only [winValue,lossTable,sum_mul,mul_assoc]
  | succ n ih =>
    cases c
    · simp only [winValue,ih,Bool.false_eq_true,ite_false,mul_add,mul_sum,sum_add_distrib]
      apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro u _ <;> ring
    simp only [winValue,ite_true,ih]
    split
    next =>
      simp only [sum_div]
      apply sum_congr rfl
      intro u _
      ring
    next =>
      simp only [←sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro u _
      ring

theorem win_factor (r : RankRow α) (c : Bool) (h : ∀ u, (r.choice u).companion = c) :
    meanFactor k a p S z r = winValue k a p S z (lossTable r) 4 ∅ c := by
  rw [meanFactor_eq,win_average]
  apply sum_congr rfl
  intro u _
  simp [win_single,loses,h]

#print axioms win_factor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
