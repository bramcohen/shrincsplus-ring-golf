import Uniform2754OrdinaryHistoryRanks
import Uniform2754OrdinaryHistoryProbePickBandsFinal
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
section
section
section
section
section
section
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

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

variable {j : Band}

theorem emptyNeed : needMask false ∅ = ∅ := by
  ext
  simp only [needMask,mem_filter,notMem_empty]
  split <;> simp

def emptyStep (u b k : ℕ) (f : Fin 4 → Bool) (Q : ℕ → Paired.Local H)
    (g : H → Status) (a : ℕ) :=
  jointSum g u b f ∅ defer
    (Paired.History2754Arrival.kept (b:=b) k ∅ g fun r =>
      quoteWord b ∅ (Q (max a (Paired.History2754Arrival.count g r)) false false) g defer r) /
    (radix b:ℚ)^Fintype.card H

theorem directStep (direct : j.val < 3) (u b k : ℕ) (d : Fin 4)
    (C : RowCost H) (p a : ℕ) (g : H → Status) (f : Fin 4 → Bool) :
    step u b k f (run u k d C j p) false false g a =
      emptyStep u b k f (run u k d C j p) g a := by
  unfold step
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · have pp : pending ∅ = false := by simp [pending]
    have aa : Paired.paid false ∅ = false := by simp [Paired.paid]
    rw [emptyNeed,pp,aa]
    rfl
  intro m _ ne
  have aa : Paired.paid false m = true := by simp [Paired.paid,nonempty_iff_ne_empty.mpr ne]
  simp only [aa,jointSum,Paired.History2754Arrival.kept,quoteWord,badRun direct,
      mul_zero,ite_self,sum_const_zero,zero_div]

def first (d : Fin 4) := (Partial.missing d).filter fun m => Partial.due false d m = ∅

theorem directExit (direct : j.val < 3) (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (a : ℕ) (g : H → Status) (x : Bits 4) :
    exit u k d C x false false g a j =
      max 0 (∑ m ∈ first d,mask g u k (stencil 7 x) ∅ m C false a j) := by
  unfold exit first
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split
  · rename_i he
    rw [he]
  exact badMask direct _ _ _ _ _ _ _ _ _ (.inr (nonempty_iff_ne_empty.mpr ‹_›))

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem plainSum (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (l : H → Paired.Role)
    (empty : ∀ j,l j=none) (F : (H → Choice) → ℚ) :
    (∑ i : Paired.Choices g u b f l,F (Paired.picked i)) =
      ∑ r ∈ Wide.available u b g,F (Choice.plain ∘ r) := by
  let o (x : H) := Paired.offers (g x) u b f (l x)
  have e (x : H) : o x = (Paired.menu (g x) u b).map Choice.plain := by
    simp only [o,empty x,Paired.offers]
  have nd (x : H) : (o x).Nodup := by
    rw [e]
    exact (uniqueMenu ..).map (fun _ _ p => Choice.plain.inj p)
  have p (x : H) (a : Fin (o x).length) :
      ∃ r ∈ Paired.menu (g x) u b,Choice.plain r = (o x).get a := by
    apply List.mem_map.mp
    exact (show (o x).get a ∈ (o x) from List.get_mem ..) |> fun h => Eq.mp (congrArg (fun l => (o x).get a ∈ l) (e x)) h
  choose r hr h using p
  refine sum_bij (fun i _ x => r x (i x)) ?_ ?_ ?_ ?_
  · intro i _
    exact Fintype.mem_piFinset.mpr fun x => List.mem_toFinset.mpr (hr x (i x))
  · intro i _ j _ eq
    funext x
    apply (nd x).get_inj_iff.mp
    rw [←h,←h,show r x (i x)=r x (j x) from congrFun eq x]
  · intro z hz
    have pick (x : H) : ∃ i : Fin (o x).length,(o x).get i = Choice.plain (z x) := by
      apply List.mem_iff_get.mp
      rw [e]
      exact List.mem_map.mpr ⟨z x,List.mem_toFinset.mp (Fintype.mem_piFinset.mp hz x),rfl⟩
    choose i hi using pick
    exact ⟨i,mem_univ _,funext fun x => Choice.plain.inj ((h x (i x)).trans (hi x))⟩
  intro i _
  exact congrArg F (funext fun x => (h x (i x)).symm)

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem emptyJoint (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) :
    jointSum g u b f ∅ defer V =
      ∑ r ∈ Wide.available u b g,∑ z,let a := Choice.plain ∘ r
        (∏ j, Paired.cost (g j) u b (defer a j) (a j)) * V a z := by
  let F (r : H → Choice) := ∑ z,(∏ j, Paired.cost (g j) u b (defer r j) (r j)) * V r z
  have no (x : ↥(∅ : Mask) × Bool) : False := notMem_empty x.1.val x.1.property
  let a : Paired.Labeling ∅ H := ⟨fun x => (no x).elim,fun {x} {_} _ => (no x).elim⟩
  have one : (univ : Finset (Labeling ∅ H)) = {a} := by
    ext l
    have e : l = a := by ext x;exact (no x).elim
    rw [mem_singleton]
    exact ⟨fun _ => e,fun _ => mem_univ _⟩
  have absent (j : H) : Paired.role a j = none := by
    unfold Paired.role
    exact dif_neg (fun ⟨x,_⟩ => no x)
  unfold jointSum
  rw [one,sum_singleton]
  exact plainSum g u b f (Paired.role a) absent F

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def paidSend (g : H → Status) (u b : ℕ) (r : H → Run) (n : ℚ) :=
  ∏ j,(Wide.fee u b (g j) (r j) * if (r j).wide then n else 1)

theorem fullSend (g : H → Status) (u b : ℕ) (r : H → Run) :
    paidSend g u b r 2 = ∏ j,Paired.cost (g j) u b false (.plain (r j)) := by
  unfold paidSend
  refine prod_congr rfl fun j _ => ?_
  cases r j <;> norm_num [Wide.fee,Paired.cost,Choice.radius,Choice.shape,Run.wide,prepaid]
  split <;> first | contradiction | rfl

theorem sends (g : H → Status) (u b : ℕ) (r : H → Run) :
    (∏ j,Paired.cost (g j) u b (defer (Choice.plain ∘ r) j) (.plain (r j))) =
      (paidSend g u b r 0 + paidSend g u b r 2)/2 := by
  let a := Choice.plain ∘ r
  have no (j : H) : (a j).radius ≠ 4 := by
    simp only [a,Function.comp_apply,Choice.radius]
    split <;> decide
  have eq := productCoupon a g u b (fun j _ e _ => (no j e.1).elim)
  have zero : ¬ Paired.has a 4 := fun ⟨j,h⟩ => no j h
  rw [fullSend]
  unfold couponFactor at eq
  rw [if_neg zero,mul_one] at eq
  change (∏ j,Paired.cost (g j) u b (defer a j) (a j)) =
    (paidSend g u b r 0 + ∏ j,Paired.cost (g j) u b false (a j))/2
  by_cases e : Paired.has a 2
  · rw [if_pos e] at eq
    obtain ⟨j,hj⟩ := e
    have h : (r j).wide = true := by
      simp only [a,Function.comp_apply,Choice.radius] at hj
      split at hj
      · assumption
      contradiction
    have f : paidSend g u b r 0 = 0 :=
      prod_eq_zero (mem_univ j) (by rw [if_pos h,mul_zero])
    rw [f]
    norm_num at eq
    linarith
  rw [if_neg e,mul_one] at eq
  have f : paidSend g u b r 0 = paidSend g u b r 2 := by
    unfold paidSend
    refine prod_congr rfl fun j _ => ?_
    have off : ¬ (r j).wide=true := fun w =>
      e ⟨j,by simp only [a,Function.comp_apply,Choice.radius,if_pos w]⟩
    rw [if_neg off,if_neg off]
  rw [f,fullSend,eq]
  change (∏ j,Paired.cost (g j) u b false (a j)) = ((∏ j,Paired.cost (g j) u b false (a j)) + ∏ j,Paired.cost (g j) u b false (a j))/2
  ring

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

open PhysicalRanks

theorem rankOnce (b : Fin 11) (r : H → Choice) (m : Mask) :
    (∑ z,avg (fun t => Masks.ind (matchesMask b.val m r z t))) /
      (radix b.val:ℚ)^Fintype.card H = History2754.coeff b r m := by
  rw [← History2754.coeffEq,avgProd]
  have eq (z : H → Fin (radix b.val)) (t : Fin (radix b.val)) :
      maskOf b r (z,t) = m ↔ matchesMask b.val m r z t := by
    simp only [maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,matchesMask]
    exact forall_congr' fun _ => by tauto
  simp only [eq,avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

def transition (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (r : H → Run) :=
  (paidSend g u b.val r 0 + paidSend g u b.val r 2)/2 *
    History2754.coeff b (Choice.plain ∘ r) m

theorem jointRanks (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (f : Fin 4 → Bool)
    (Y : (H → Choice) → ℚ) :
    jointSum g u b.val f ∅ defer
      (fun r z => avg (fun t => Masks.ind (matchesMask b.val m r z t)) * Y r)
      / (radix b.val:ℚ)^Fintype.card H =
    ∑ r ∈ Wide.available u b.val g,transition g u b m r * Y (Choice.plain ∘ r) := by
  rw [emptyJoint,sum_div]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [Function.comp_apply]
  rw [← mul_sum,←sum_mul,transition,←sends,←rankOnce]
  ring

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

abbrev activations (g : H → Status) (r : H → Run) :=
  Paired.History2754Arrival.count g (Choice.plain ∘ r)

def priced (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y : (H → Choice) → ℚ) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then Y (Choice.plain ∘ r) else 0)

theorem jointCut (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (f : Fin 4 → Bool)
    (Y : (H → Choice) → ℚ) :
    jointSum g u b.val f ∅ defer (Paired.History2754Arrival.kept (b:=b.val) k ∅ g
      (fun r z => avg (fun t => Masks.ind (matchesMask b.val m r z t)) * Y r))
      / (radix b.val:ℚ)^Fintype.card H = priced g u k b m Y := by
  unfold priced activations
  rw [← jointRanks g u b m f (fun r =>
    if Paired.History2754Arrival.count g r < k then Y r else 0)]
  simp only [jointSum,Paired.History2754Arrival.kept,card_empty,zero_mul,add_zero,mul_ite,mul_zero]

theorem pricedStep (g : H → Status) (u k : ℕ) (b : Fin 11) (f : Fin 4 → Bool)
    (Q : ℕ → Paired.Local H) (a : ℕ) :
    emptyStep u b.val k f Q g a = priced g u k b ∅ (fun r =>
      Q (max a (Paired.History2754Arrival.count g r)) false false (afterwards b.val g defer r)) :=
  jointCut g u k b ∅ f _

theorem pricedMask (g : H → Status) (u k : ℕ) (m : Mask) (f : Fin 4 → Bool)
    (C : RowCost H) (a : ℕ) (j : Band) :
    mask g u k f ∅ m C false a j = priced g u k 7 m (last u k C false ∅ a j m g) :=
  jointCut g u k 7 m f _

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def directRun (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) :
    ℕ → ℕ → (H → Status) → ℚ
  | 0 => fun a g => max 0 (∑ m ∈ first d,priced g u k 7 m (last u k C false ∅ a j m g))
  | p+1 => fun a g =>
      let b : Fin 11 := ⟨7-(p+1),by omega⟩
      priced g u k b ∅ (fun r =>
        directRun u k d C j p (max a (Paired.History2754Arrival.count g r))
          (afterwards b.val g defer r))

theorem directEq {j : Band} (direct : j.val < 3) (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (p a : ℕ) (g : H → Status) :
    run u k d C j p a false false g = directRun u k d C j p a g := by
  induction p generalizing a g with
  | zero =>
    simp only [run,directExit direct,pricedMask,directRun,avgConst]
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have eq (f : Bits 4) : step u b.val k (stencil b.val f) (run u k d C j p) false false g a =
        directRun u k d C j (p+1) a g := by
      rw [directStep direct,pricedStep,directRun]
      simp only [ih,b]
    rw [run]
    exact (congrArg avg (funext eq)).trans (avgConst ..)

def directRate (C : Costs) (cut : ℕ) (j : Band) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4,Load.unitCap k *
    Paired.normalized (Event.width k) false (fun _ _ _ =>
      directRun (Event.width k) cut d (C k (i.val+1) d) j 7 0)

theorem directBill (C : Costs) (cut : ℕ) {j : Band} (direct : j.val < 3) :
    bill C cut j = directRate C cut j := by
  funext k i
  simp only [bill,directRate,root,Paired.normalized,Paired.numerator,directEq direct]

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem transferPos (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ transition g u b m r := by
  rw [transition,←sends,←rankOnce]
  exact mul_nonneg (prod_nonneg (fun _ _ => Paired.costPos ..))
    (div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity))

theorem pricedMono (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y Z : (H → Choice) → ℚ)
    (p : ∀ r ∈ Wide.available u b.val g,activations g r < k →
      Y (Choice.plain ∘ r) ≤ Z (Choice.plain ∘ r)) :
    priced g u k b m Y ≤ priced g u k b m Z := by
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (transferPos ..)
  split
  · exact p r hr ‹_›
  exact le_rfl

theorem pricedNN (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y : (H → Choice) → ℚ)
    (p : ∀ r ∈ Wide.available u b.val g,activations g r < k → 0 ≤ Y (Choice.plain ∘ r)) :
    0 ≤ priced g u k b m Y := by
  refine sum_nonneg fun r hr => mul_nonneg (transferPos ..) ?_
  split
  · exact p r hr ‹_›
  exact le_rfl

theorem noClip {C : RowCost H} (nn : ∀ m g r b,0 ≤ C m g r b)
    (u k : ℕ) (d : Fin 4) (j : Band) (a : ℕ) (g : H → Status) :
    directRun u k d C j 0 a g =
      ∑ m ∈ first d,priced g u k 7 m (last u k C false ∅ a j m g) := by
  rw [directRun]
  refine max_eq_right (sum_nonneg fun m _ => pricedNN _ _ _ _ _ _ fun r _ _ => ?_)
  unfold last plainKeep
  refine sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) ?_
  simp only [limitedRow]
  split_ifs <;> first | exact le_rfl | exact le_min (nn ..) (by norm_num)

end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
