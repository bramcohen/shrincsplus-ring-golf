import SourceBatch2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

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

#print axioms tabulateB_eq
#print axioms emitB_eq
#print axioms value_sumB
#print axioms columns_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
