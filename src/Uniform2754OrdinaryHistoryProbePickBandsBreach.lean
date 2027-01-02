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
section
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
end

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
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
