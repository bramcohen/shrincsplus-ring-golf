import Uniform2754OrdinaryHistoryProbePickBandsTariffs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def GuideCheck (choose : Guide) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (j : Band) (Y : WordPrice) :=
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ first d,∀ r ∈ Wide.available u 7 g,
    0 < transition g u 7 m r → activations g r < 26 →
    ∀ z ∈ Wide.available u 8 (moved 7 g r),activations (moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (moved 7 g r x) (z x)) →
      tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j →
      Tariffs u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v))

theorem directPrice (choose : Guide) {j : Band} (direct : j.val < 3) (Y : Tables)
    (cert : ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d, GuideCheck choose i n d j (Y i n d)) :
    tableCost (bill (netComputed choose) 26 j) ≤ tableCost (directEstimate j Y) := by
  refine matrixBound _ direct Y ?_
  intro i n lo hi d a g h m hm r hr e l z hz v w t
  exact (min_le_left ..).trans (tariffRow (cert i n lo hi d a g h m hm r hr e l z hz v w t))

theorem fourPrices (choose : Guide) (Y : Band → Tables) (p : Band → ℚ)
    (cert : ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,GuideCheck choose i n d j (Y j i n d))
    (direct : ∀ j : Band,j.val < 3 → tableCost (directEstimate j (Y j)) ≤ p j/10^6)
    (duty : ∀ j : Band,3 ≤ j.val → tableCost (bill (netComputed choose) 26 j) ≤ p j/10^6) :
    tableCost actualFour ≤ ((∑ j,p j)+123/1000)/10^6 := by
  refine separated choose p ?_
  intro j
  by_cases h : j.val < 3
  · exact (directPrice choose h (Y j) (cert j h)).trans (direct j h)
  exact duty j (by omega)

end Cohorts
end Seam.PhysicalSum.Bands
end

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

end Seam.PhysicalSum.Bands
end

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

end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
