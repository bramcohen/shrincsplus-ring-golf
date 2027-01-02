import SourceBatch2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

section
abbrev FourCounts := ℕ × ℕ × ℕ × ℕ

def tabulateB (f : ℕ → Batch FourCounts) : ℕ → Batch FourCounts
  | 0 => []
  | n+1 => f n ++ tabulateB f n

def emitB (x : FourCounts) (w : ℕ) : Batch FourCounts :=
  if w = 0 then [] else [(x,w)]

theorem tabulateB_eq (F : FourCounts → ℕ) (f : ℕ → Batch FourCounts) (n : ℕ) :
    value F (tabulateB f n) = ∑ i ∈ range n, value F (f i) := by
  induction n with
  | zero => simp [tabulateB,value]
  | succ n ih => rw [tabulateB,append_eq,ih,sum_range_succ,add_comm]

theorem emitB_eq (F : FourCounts → ℕ) (x : FourCounts) (w : ℕ) :
    value F (emitB x w) = w * F x := by
  by_cases h : w = 0 <;> simp [emitB,h,value]

theorem value_sumB {α ι : Type} (xs : Batch α) (S : Finset ι) (F : ι → α → ℕ) :
    (∑ i ∈ S, value (F i) xs) = value (fun x => ∑ i ∈ S, F i x) xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    rcases x with ⟨a,n⟩
    simp only [value,Finset.sum_add_distrib,ih,Finset.mul_sum]

def firstMix (q : ℕ) (s : Marked) :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  tabulateB (fun r => emitB (k,i,s.one,r)
    (picks N (s.base.two+s.base.three) (s.two+s.three) r)) (N+1)

def nextMix (x : FourCounts) :=
  let (k,i,f,r) := x
  tabulateB (fun n => tabulateB (fun a =>
    emitB (k,n,r-n+a,i-a) (r.choose n * picks i i f a)) (i+1)) (r+1)

def countIndex (w : ℕ) (x : FourCounts) :=
  let (a,b,c,d) := x
  ((a*32+b)*w+c)*32+d

def columns (q : ℕ) (xs : Batch Marked) :=
  RetainBatch2752.radix (countIndex 32) 20 (expand nextMix
    (RetainBatch2752.radix (countIndex 2) 16 (expand (firstMix q) xs)))

variable (P : Shelf) (E : Catalogue) (u q : ℕ) (d : Fin 4)

def columnCost (m : Mask) (x : FourCounts) :=
  let (k,n,L,l) := x
  ∑ b ∈ range (L+1), L.choose b * billNat P E u q d m k n b (L-b) l

theorem columns_eq (xs : Batch Marked) :
    (∑ m ∈ first d, value (columnCost P E u q d m) (columns q xs)) =
      value (terminalNat P E u q d) xs := by
  simp only [columns,radix_eq,expand_eq]
  rw [value_sumB]
  refine congrArg (fun f => value f xs) ?_
  funext s
  simp only [firstMix,nextMix,tabulateB_eq,emitB_eq,columnCost,terminalNat,
    Finset.mul_sum,mul_assoc]
end

section
variable (P : Shelf) (E : Catalogue) (u q : ℕ) (d : Fin 4) (m : Mask)

def frontBatch (x : FourCounts) : Batch FourCounts :=
  let (k,n,L,l) := x
  if n < 26 then tabulateB (fun j =>
    emitB (k+n,j,L,l) (frontPeak P u m k n j)) (k+n+1)
  else []

def rearCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), L.choose b *
    if b < 26 then
      ∑ c ∈ range (j+b+1), ∑ v, rearPeak E v j b c *
        cellNat (raw q d m v K j b (L-b)) q K j b c (L-b) l *
        2^(278-cellShift q (K-j) (L-b))
    else 0

theorem frontBatch_eq (x : FourCounts) :
    value (rearCost E q d m) (frontBatch P u m x) =
      columnCost P E u q d m x := by
  rcases x with ⟨k,n,L,l⟩
  by_cases hn : n < 26
  · simp only [frontBatch,if_pos hn,tabulateB_eq,emitB_eq,rearCost,columnCost,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b < 26
    · simp only [billNat,if_pos hb,if_pos (And.intro hn hb),Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm]
    · simp [billNat,hb]
  · simp [frontBatch,hn,value,columnCost,billNat]

def fronts (xs : Batch FourCounts) :=
  RetainBatch2752.radix (countIndex 32) 20 (expand (frontBatch P u m) xs)

theorem fronts_eq (xs : Batch Marked) :
    (∑ z ∈ first d, value (rearCost E q d z) (fronts P u z (columns q xs))) =
      value (terminalNat P E u q d) xs := by
  rw [← columns_eq]
  simp only [fronts,radix_eq,expand_eq,frontBatch_eq]
end

theorem pulseSum (c y A B C : ℕ) (hc : 6 ≤ c) :
    contracted c y A B C = 8^(A+B+C) * (if y = 0 then 2^74 else 0) := by
  have vanish (u v w : ℕ) (h : y+u+v+w ≠ 0) :
      coefficient c y A B C u v w = 0 := by
    simp [coefficient,priceTick,hc,h]
  unfold contracted
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [coefficient,priceTick,hc]
      · intro w _ hw
        exact vanish _ _ _ (by omega)
    · intro v _ hv
      exact Finset.sum_eq_zero fun w _ => vanish _ _ w (by omega)
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => vanish u v w (by omega)

theorem pulseScaled (c h y B C : ℕ) (hc : 6 ≤ c) (hh : c ≤ h) :
    contracted c y (h-c) B C * 8^c =
      8^(h+B+C) * (if y = 0 then 2^74 else 0) := by
  rw [pulseSum _ _ _ _ _ hc,mul_right_comm,← pow_add,
    show h-c+B+C+c = h+B+C by omega]

theorem pulseCell (F : RawFee) (q K j b c p l : ℕ) (hc : 6 ≤ c) (hh : c ≤ j+b) :
    cellNat F q K j b c p l = cellNat F q K j b 6 p l := by
  simp only [cellNat,mul_assoc]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc (contracted c y _ _ _),← mul_assoc (contracted 6 y _ _ _),
    pulseScaled c (j+b) _ _ _ hc hh,pulseScaled 6 (j+b) _ _ _ le_rfl (hc.trans hh)]

end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
