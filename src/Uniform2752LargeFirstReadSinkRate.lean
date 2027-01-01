import Uniform2752LargeFirstReadBoardCost
import Uniform2752LargeFirstReadNet

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {t : Timeline} {c : Change} {p : Tariff} {k : Fin 3}
    (r : Ticket) (x : p.History k t c)

def extraRate (law : Fin 11 → Law) (a : Extras t c) : ℚ :=
  ((((law a.1).price (t.state a.1.castSucc).2 -
    Reads.runRank t c (p.runPoint k t r c x) a : ℕ) : ℚ) / 4096)

def runRate (law : Fin 11 → Law) (a : Runs t c) : ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (extraRate r x law) (fun _ => 1/2)) a *
    (1 / (p.volume k t r c x a : ℚ))

theorem runRate_nn (law : Fin 11 → Law) (a : Runs t c) : 0 ≤ runRate r x law a := by
  apply mul_nonneg _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
  rcases a with a|a|a
  · exact zero_le_one
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℚ) ≤ 4096)
  exact div_nonneg zero_le_one (by norm_num : (0 : ℚ) ≤ 2)

theorem extra_total (law : Fin 11 → Law) (z : Fin 11) :
    (∏ i : Fin ((t.arrivals z).val - must (compulsory c z)), extraRate r x law ⟨z,i⟩) =
      Rank.orderedPrice (law z) (compulsory c z) (t.state z.castSucc) (t.arrivals z) := by
  let b := p.readRows k t r (∅ : Finset (Fin 1)) c x 0 (fun (_ : Unit) _ => none)
    (fun _ : Observations Empty Empty 0 => atPoint 0 0) (fun _ : Empty => 0) (fun _ _ => 0)
  have eq := b.ordered_product b.rowNumber z
    (stable_sorted (fun v => priority (b.loc v)) rowTie) (law z)
  simp_rw [b.excluded_run] at eq
  exact eq

theorem run_total (law : Fin 11 → Law) :
    (∏ a, runRate r x law a) =
      (∏ z, Rank.orderedPrice (law z) (compulsory c z) (t.state z.castSucc) (t.arrivals z)) *
        (1/2 : ℚ)^Fintype.card (Fixed c) * ∏ a, (1 / (p.volume k t r c x a : ℚ)) := by
  unfold runRate
  rw [prod_mul_distrib]
  congr 1
  simp only [Runs,Extras,Fintype.prod_sum_type,Fintype.prod_sigma,
    Sum.elim_inl,Sum.elim_inr,prod_const_one,one_mul,prod_const,card_univ,extra_total]

#print axioms extra_total
#print axioms run_total
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
