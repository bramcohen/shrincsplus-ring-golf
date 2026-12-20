import Uniform2754HighSourceOrderedEventOrdRankMixTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem counts_swap (x y : RankRow α) (rs : List (RankRow α)) (j : ℕ) :
    meanCounts k a p S (x :: y :: rs) j =
      meanCounts k a p S (y :: x :: rs) j := by
  by_cases h : j = 0
  · simp only [meanCounts,h,ite_true]
    ring
  simp only [meanCounts,h,ite_false]
  ring

theorem counts_perm {rs ts : List (RankRow α)} (h : rs.Perm ts) (j : ℕ) :
    meanCounts k a p S rs j = meanCounts k a p S ts j := by
  induction h generalizing j with
  | nil => rfl
  | cons i h ih => simp only [meanCounts,ih]
  | swap i l xs => exact counts_swap k a p S l i xs j
  | trans _ _ ih₁ ih₂ => exact (ih₁ j).trans (ih₂ j)

theorem table_perm (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)
    {rs ts : List (RankRow α)} (h : rs.Perm ts) :
    meanTable k a p paid fee tail g rs = meanTable k a p paid fee tail g ts := by
  unfold meanTable
  simp only [h.length_eq,counts_perm k a p _ h]

#print axioms table_perm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
