import Uniform2754OrdinaryHistoryProbePickBandsPaid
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

def breach (u k : ℕ) (b : Fin 11) (d : Fin 4) (C : RowCost H)
    (j : Band) (g : H → Status) (f : Fin 4 → Bool) :=
  if j=4 then
    ∑ m ∈ (univ : Finset Mask).erase ∅,jointSum g u b.val f (needMask false m) defer
      (Paired.History2754Arrival.kept (b:=b.val) k (needMask false m) g
        (quoteWord b.val m (keptRoll u k d C (7-(b.val+1)) (pending m) true) g defer)) /
      (radix b.val:ℚ)^Fintype.card H
  else 0

theorem stepBreach (u k : ℕ) (b : Fin 11) (d : Fin 4) (C : RowCost H)
    (j : Band) (hj : 3 ≤ j.val) (g : H → Status) (a : ℕ) (f : Fin 4 → Bool) :
    step u b.val k f (run u k d C j (7-(b.val+1))) false false g a =
      priced g u k b ∅ (fun r =>
        run u k d C j (7-(b.val+1)) (max a (Paired.History2754Arrival.count g r))
          false false (afterwards b.val g defer r)) + breach u k b d C j g f := by
  rw [step,← add_sum_erase _ _ (mem_univ ∅)]
  congr 1
  · have pp : pending ∅ = false := by simp [pending]
    have aa : Paired.paid false ∅ = false := by simp [Paired.paid]
    rw [emptyNeed,pp,aa]
    exact pricedStep g u k b f _ a
  have aa (m : Mask) (ne : m ∈ (univ : Finset Mask).erase ∅) : Paired.paid false m = true := by
    simp [Paired.paid,nonempty_iff_ne_empty.mpr (mem_erase.mp ne).1]
  unfold breach
  split
  · rename_i e
    refine sum_congr rfl fun m hm => ?_
    simp only [aa m hm,jointSum,Paired.History2754Arrival.kept,quoteWord,paidRun _ _ _ _ _ hj,if_pos e]
  rename_i e
  refine sum_eq_zero fun m hm => ?_
  simp only [aa m hm,jointSum,Paired.History2754Arrival.kept,quoteWord,
    paidRun _ _ _ _ _ hj,e,if_false,mul_zero,ite_self,sum_const_zero,zero_div]

def firstLoss (u k : ℕ) (d : Fin 4) (C : RowCost H)
    (j : Band) (b : Fin 11) (g : H → Status) :=
  if b.val=7 then avg fun x => max 0 (∑ m ∈ Partial.missing d,
    if (Partial.due false d m).Nonempty ∧ j=3
    then maskKept g u k (stencil 7 x) (Partial.due false d m) m C else 0)
  else avg fun x => breach u k b d C j g (stencil b.val x)

theorem firstExit (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band)
    (hj : 3 ≤ j.val) (a : ℕ) (g : H → Status) :
    run u k d C j 0 a false false g = firstLoss u k d C j 7 g := by
  rw [firstLoss,if_pos (by decide)]
  simp only [run,exit,dutyMask _ _ _ _ _ _ _ _ _ _ hj,Bool.false_eq_true,
    false_and,false_or,true_and]

#print axioms stepBreach
#print axioms firstExit
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
