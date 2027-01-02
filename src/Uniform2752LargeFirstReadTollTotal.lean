import Uniform2752LargeFirstReadTollDates
import Uniform2752LargeFirstReadNet

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem toll_total (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (M : Fin 11 → Miss)
    {c : Change} (hc : timed c) (ok : passing j t M) (unit : (p.rates k).price j = 1) :
    (∏ s : ↥(paidDates j M c), (p.rates k).price s.val) *
      (∏ z, Rank.orderedPrice ((p.rates k).law z) (compulsory c z)
        (t.state z.castSucc) (t.arrivals z)) ≤ ∏ z, p.netPrice k t c j z (M z) := by
  rw [toll_dates j t M hc ok _ p.initial unit, ← prod_mul_distrib]
  have nn (z : Fin 11) : 0 ≤ Rank.orderedPrice ((p.rates k).law z) (compulsory c z)
      (t.state z.castSucc) (t.arrivals z) := by
    unfold Rank.orderedPrice
    dsimp only
    positivity
  apply prod_le_prod
  · exact fun z _ => mul_nonneg (Slots.toll0 ..) (nn z)
  · intro z _
    rw [mul_comm]
    unfold netPrice
    dsimp only
    refine mul_le_mul_of_nonneg_right ?_ (Slots.toll0 ..)
    apply le_mul_of_one_le_left (nn z)
    split
    · exact one_le_pow₀ (by norm_num)
    · exact le_rfl

#print axioms toll_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
