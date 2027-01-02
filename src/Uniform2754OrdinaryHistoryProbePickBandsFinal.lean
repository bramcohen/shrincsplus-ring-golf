import Uniform2754OrdinaryHistoryProbePickGuide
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
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

abbrev Band := Fin 5

theorem collect {A : Type} (S : Finset A) (V : A → ℚ) (W : Band → A → ℚ)
    (h : ∀ a,V a ≤ ∑ j,W j a) :
    ∑ a ∈ S,V a ≤ ∑ j,∑ a ∈ S,W j a := by
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun a _ => h a

theorem ratios (c v : ℚ) (w : Band → ℚ) (p : 0 ≤ c) (h : v ≤ ∑ j,w j) :
    v/c ≤ ∑ j,w j/c := by
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h p

theorem shares (c v : ℚ) (w : Band → ℚ) (p : 0 ≤ c) (h : v ≤ ∑ j,w j) :
    c*v ≤ ∑ j,c*w j := by
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h p

theorem collectAvg {A : Type} [Fintype A] (V : A → ℚ) (W : Band → A → ℚ)
    (h : ∀ a,V a ≤ ∑ j,W j a) : avg V ≤ ∑ j,avg (W j) := by
  unfold avg
  exact ratios _ _ _ (Nat.cast_nonneg _) (collect _ _ _ h)

theorem collectJoint (g : H → Status) (u b k : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ)
    (W : Band → (H → Choice) → (H → Fin (radix b)) → ℚ)
    (h : ∀ r t,V r t ≤ ∑ j,W j r t) :
    jointSum g u b f m defer (Paired.History2754Arrival.kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H ≤
      ∑ j,jointSum g u b f m defer (Paired.History2754Arrival.kept (b:=b) k m g (W j)) / (radix b:ℚ)^Fintype.card H := by
  refine ratios _ _ _ (by positivity) ?_
  unfold jointSum
  refine collect _ _ _ fun a => collect _ _ _ fun i => collect _ _ _ fun z => ?_
  dsimp only
  refine shares _ _ _ (prod_nonneg fun _ _ => Paired.costPos ..) ?_
  unfold Paired.History2754Arrival.kept
  by_cases e : Paired.History2754Arrival.count g (Paired.picked i) < k+m.card*2
  · simp only [if_pos e]
    exact h _ _
  simp only [if_neg e,sum_const_zero,le_refl]

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def tag (s : Bool) (l : Mask) (a : ℕ) : Band :=
  if s then 4 else if l.Nonempty then 3 else if a ≤ 3 then 0 else if a ≤ 7 then 1 else 2

def last (u k : ℕ) (C : RowCost H) (s : Bool) (l : Mask) (a : ℕ) (j : Band) :
    Witness.Strategy H := fun m g r =>
  let h := afterwards 7 g defer r
  plainKeep u 8 k h fun z =>
    if tag s l (max (max a (Paired.History2754Arrival.count g r)) (Paired.History2754Arrival.count h (Choice.plain ∘ z))) = j then
      limitedRow C m g r z else 0

theorem collectLast (u k : ℕ) (C : RowCost H) (s : Bool) (l : Mask) (a : ℕ)
    (m : Mask) (g : H → Status) (r : H → Choice) :
    lastKept u k C m g r = ∑ j,last u k C s l a j m g r := by
  unfold lastKept last plainKeep
  try dsimp only
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  by_cases e : Paired.History2754Arrival.count (afterwards 7 g defer r) (Choice.plain ∘ x) < k
  · simp only [if_pos e]
    simp
  simp only [if_neg e,sum_const_zero]

def mask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (s : Bool) (a : ℕ) (j : Band) :=
  jointSum g u 7 f l defer (Paired.History2754Arrival.kept (b:=7) k l g (afterCost 7 m (last u k C s l a j m) g)) /
    (radix 7:ℚ)^Fintype.card H

theorem collectMask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask)
    (C : RowCost H) (s : Bool) (a : ℕ) :
    maskKept g u k f l m C ≤ ∑ j,mask g u k f l m C s a j := by
  unfold maskKept mask
  refine collectJoint _ _ _ _ _ _ _ _ fun r t => ?_
  unfold afterCost
  exact shares _ _ _ (nonnegAvg _) (collectLast u k C s l a m g r).le

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def exit (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i s : Bool)
    (g : H → Status) (a : ℕ) (j : Band) :=
  max 0 (∑ m ∈ Partial.missing d,mask g u k (stencil 7 x) (Partial.due i d m) m C s a j)

theorem collectExit (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i s : Bool)
    (g : H → Status) (a : ℕ) :
    exitKept u k d C x i g ≤ ∑ j,exit u k d C x i s g a j := by
  unfold exitKept exit
  apply max_le (sum_nonneg fun _ _ => le_max_left ..)
  refine le_trans ?_ (sum_le_sum fun _ _ => le_max_right ..)
  exact collect _ _ _ fun _ => collectMask .. 

def step (u b k : ℕ) (f : Fin 4 → Bool) (Q : ℕ → Paired.Local H)
    (i s : Bool) (g : H → Status) (a : ℕ) :=
  ∑ d : Mask,jointSum g u b f (needMask i d) defer
    (Paired.History2754Arrival.kept (b:=b) k (needMask i d) g fun r =>
      quoteWord b d (Q (max a (Paired.History2754Arrival.count g r)) (pending d) (Paired.paid s d)) g defer r) /
    (radix b:ℚ)^Fintype.card H

theorem collectStep (u b k : ℕ) (f : Fin 4 → Bool) (F : Paired.Local H)
    (Q : Band → ℕ → Paired.Local H)
    (h : ∀ a i s g,F i s g ≤ ∑ j,Q j a i s g)
    (i s : Bool) (g : H → Status) (a : ℕ) :
    keepFee u b k f defer (fun _ => F) i s g ≤ ∑ j,step u b k f (Q j) i s g a := by
  unfold keepFee step
  refine collect _ _ _ fun d => collectJoint _ _ _ _ _ _ _ _ fun r t => ?_
  unfold quoteWord
  exact shares _ _ _ (nonnegAvg _) (h _ _ _ _)

def run (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) : ℕ → ℕ → Paired.Local H
  | 0 => fun a i s g => avg fun x => exit u k d C x i s g a j
  | p+1 => fun a i s g =>
    let c := 7-(p+1)
    avg fun f => step u c k (stencil c f) (run u k d C j p) i s g a

theorem collectRun (u k : ℕ) (d : Fin 4) (C : RowCost H)
    (p a : ℕ) (i s : Bool) (g : H → Status) :
    keptRoll u k d C p i s g ≤ ∑ j,run u k d C j p a i s g := by
  induction p generalizing a i s g with
  | zero =>
    simp only [keptRoll,run]
    exact collectAvg _ _ fun x => collectExit ..
  | succ p ih =>
    simp only [keptRoll,run]
    exact collectAvg _ _ fun f => collectStep _ _ _ _ _ _ ih _ _ _ _

end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def root (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) :=
  Paired.normalized u false (fun _ => run u k d C j 7 0)

theorem collectRoot (u k : ℕ) (d : Fin 4) (C : RowCost H) :
    rawKept u k d C ≤ ∑ j,root u k d C j := by
  unfold rawKept root Paired.normalized Paired.numerator
  refine ratios _ _ _ (by positivity) ?_
  exact collect _ _ _ fun _ => shares _ _ _ (by positivity) (collectRun ..)

def bill (C : Costs) (cut : ℕ) (j : Band) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4,
    Load.unitCap k * root (Event.width k) cut d (C k (i.val+1) d) j

theorem collectBill (C : Costs) (cut : ℕ) :
    tableCost (posted C cut) ≤ ∑ j,tableCost (bill C cut j) := by
  have e : (∑ j,tableCost (bill C cut j)) = tableCost (fun k i => ∑ j,bill C cut j k i) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro k i
  unfold posted bill
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,sum_const_zero,le_refl]
  simp only [if_neg low]
  exact collect _ _ _ fun d => shares _ _ _ (Load.capPos k) (collectRoot ..)

theorem separated (choose : Guide) (price : Band → ℚ)
    (receipt : ∀ j,tableCost (bill (netComputed choose) 26 j) ≤ price j/10^6) :
    tableCost actualFour ≤ ((∑ j,price j)+123/1000)/10^6 := by
  apply numerical26 choose
  apply (collectBill _ _).trans
  rw [sum_div]
  exact sum_le_sum fun j _ => receipt j

end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
