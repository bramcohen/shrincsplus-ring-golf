import Uniform2754HighSourceOrderedEventOrdGuardTerms

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (rankEquiv Rank)
open _root_.Short2755.Primary.RootGame.Alias29.FastPairs (cell aa bb cc multiplicity multiplicityEq)

theorem evaluate_eq (q c n : ℕ) :
    runGuard q c n = ∑ i ∈ range n,
      (multiplicity i : ℤ) * eightTerms q c (cell (aa i) (bb i) (cc i)) := by
  induction n with
  | zero => simp [runGuard]
  | succ n ih => rw [runGuard,ih,sum_range_succ]

theorem total_eq (q c : ℕ) : total q c = runGuard q c 165 := by
  rw [total,←Equiv.sum_comp rankEquiv,evaluate_eq,←Fin.sum_univ_eq_sum_range]
  simp only [lastOf,Equiv.symm_apply_apply,words_exact]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [multiplicityEq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem evaluate_price (q c : ℕ) :
    lastPrice q c = (runGuard q c 165 : ℚ) / (255 * divisor q c) := by
  rw [integer_last,total_eq]

#print axioms evaluate_price
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
