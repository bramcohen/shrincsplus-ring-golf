import Uniform2754OrdinaryHistoryProbePickBandsFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

variable {j : Band}

theorem directTag (direct : j.val < 3) (s : Bool) (l : Mask) (a : ℕ)
    (seen : s=true ∨ l.Nonempty) : tag s l a ≠ j := by
  intro e
  subst j
  unfold tag at direct
  rcases seen with h|h
  · rw [if_pos h] at direct
    exact (by decide : ¬(4:Band).val < 3) direct
  rw [if_pos h] at direct
  split at direct
  · exact (by decide : ¬(4:Band).val < 3) direct
  exact (by decide : ¬(3:Band).val < 3) direct

theorem badMask (direct : j.val < 3) (g : H → Status) (u k : ℕ)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) (s : Bool) (a : ℕ)
    (seen : s=true ∨ l.Nonempty) : mask g u k f l m C s a j = 0 := by
  have no (z : ℕ) := directTag direct s l z seen
  have zero (r : H → Choice) : last u k C s l a j m g r = 0 := by
    simp only [last,plainKeep,if_neg (no _),ite_self,mul_zero,sum_const_zero]
  simp only [mask,jointSum,Paired.History2754Arrival.kept,afterCost,zero,mul_zero,
    ite_self,sum_const_zero,zero_div]

theorem badRun (direct : j.val < 3) (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (p a : ℕ) (i : Bool) (g : H → Status) :
    run u k d C j p a i true g = 0 := by
  induction p generalizing a i g with
  | zero =>
    simp only [run,exit,badMask direct _ _ _ _ _ _ _ true _ (.inl rfl),
      sum_const_zero,max_self,avg,zero_div]
  | succ p ih =>
    simp only [run,step,jointSum,Paired.History2754Arrival.kept,quoteWord,
      Paired.paid,Bool.true_or,ih,mul_zero,ite_self,sum_const_zero,zero_div,avg]

#print axioms badRun
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
