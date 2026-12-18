import Uniform2754OrdinaryHistoryProbePickBandsGuide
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

theorem dutyMask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask)
    (C : RowCost H) (s : Bool) (a : ℕ) (j : Band) (hj : 3 ≤ j.val) :
    mask g u k f l m C s a j =
      if (s=true ∧ j=4) ∨ (s=false ∧ l.Nonempty ∧ j=3)
      then maskKept g u k f l m C else 0 := by
  have e (n : ℕ) : tag s l n = j ↔ (s=true ∧ j=4) ∨ (s=false ∧ l.Nonempty ∧ j=3) := by
    cases s
    · by_cases h : l.Nonempty
      · simp [tag,h,eq_comm]
      simp [tag,h]
      split_ifs <;> intro he <;> subst j <;> norm_num at hj
    simp [tag,eq_comm]
  split
  · rename_i p
    have eq : last u k C s l a j = lastKept u k C := by
      funext x y z
      simp only [last,lastKept,if_pos ((e _).mpr p)]
    rw [mask,eq]
    rfl
  rename_i p
  have no (z : ℕ) := mt (e z).mp p
  have zero (r : H → Choice) : last u k C s l a j m g r = 0 := by
    simp only [last,plainKeep,if_neg (no _),ite_self,mul_zero,sum_const_zero]
  simp only [mask,jointSum,Paired.History2754Arrival.kept,afterCost,zero,mul_zero,
    ite_self,sum_const_zero,zero_div]

theorem paidRun (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (hj : 3 ≤ j.val)
    (p a : ℕ) (i : Bool) (g : H → Status) :
    run u k d C j p a i true g =
      if j=4 then keptRoll u k d C p i true g else 0 := by
  induction p generalizing a i g with
  | zero =>
    by_cases e : j=4
    · subst j
      simp only [run,exit,dutyMask _ _ _ _ _ _ _ _ _ _ hj,keptRoll,exitKept,
        and_self,true_or,if_true]
    simp only [run,exit,dutyMask _ _ _ _ _ _ _ _ _ _ hj,e,Bool.true_eq_false,
      false_and,and_false,or_self,if_false,sum_const_zero,max_self,avg,zero_div]
  | succ p ih =>
    by_cases e : j=4
    · simp only [run,step,keptRoll,keepFee,jointSum,Paired.History2754Arrival.kept,quoteWord,Paired.paid,Bool.true_or,ih,if_pos e]
    simp only [run,step,jointSum,Paired.History2754Arrival.kept,quoteWord,
      Paired.paid,Bool.true_or,ih,e,if_false,mul_zero,ite_self,sum_const_zero,zero_div,avg]

#print axioms paidRun
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
