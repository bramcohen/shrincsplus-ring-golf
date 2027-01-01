import SourceShortSpan2752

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

def hornerRead (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  (List.range (n+1)).foldr (fun i a => f i + r*a) 0

theorem hornerAux (n : ℕ) (f : ℕ → ℕ) (r z : ℕ) :
    (List.range n).foldr (fun i a => f i + r*a) z =
      (∑ i ∈ range n, f i * r^i) + r^n*z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, Nat.mul_add, Nat.pow_succ]
    rw [Nat.mul_comm (f n), Nat.add_assoc, Nat.mul_assoc]

theorem hornerRead_eq (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    hornerRead n f r = seriesRead n f r := by
  rw [hornerRead, hornerAux, Nat.mul_zero, Nat.add_zero, seriesRead]

def hornerFee (F : RawFee) (q a p r : ℕ) :=
  ∑ s ∈ range (a+1), a.descFactorial s * 4^(a-s) *
    (4*r+8)^(a-s) * hornerRead q (gridRow F p s) r

def hornerWeight (h D : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  ∑ c ∈ (range (h+1)).filter (fun c => c < 6),
    if W c = 0 then 0 else W c * 8^c * (8*r+8)^(h-c) *
      hornerRead D (fun i => priceTick c (D-i)) r

def hornerSpan (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) (r : ℕ) :=
  hornerWeight h (q+h+a+l+T) W r *
    ((4*r+8)^l * (r+8)^T * hornerFee F q a p r)

theorem hornerSpan_eq (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :
    hornerSpan F q h a p l T W = shortSpan F q h a p l T W := by
  funext r
  simp only [hornerSpan, hornerWeight, hornerFee, hornerRead_eq, shortSpan, shortRead, feeRead]

def hornerCost (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :=
  let f := hornerSpan F q h a p l T W
  let d := (f 1).log2 + 1
  let M := tailMass h W
  (f (2^d) >>> (d*(q+h+a+l+T))) % (2^d) +
    if M = 0 then 0 else M * tailConstant F q h a p l T

theorem hornerCost_eq (F : RawFee) (q h a p l T : ℕ) (W : ℕ → ℕ) :
    hornerCost F q h a p l T W = shortCost F q h a p l T W := by
  simp only [hornerCost, hornerSpan_eq, shortCost, shortDigit]

#print axioms hornerAux
#print axioms hornerRead_eq
#print axioms hornerSpan_eq
#print axioms hornerCost_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
