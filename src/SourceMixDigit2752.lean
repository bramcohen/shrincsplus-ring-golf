import SourceAdaptiveMove2752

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

def digitPicks (N g m : ℕ) :=
  let y := min N g
  let z := min y m
  prefixDigit z (y-z) (N-y) (N-y) 1 1

theorem mix_coeff (A B n r : ℕ) :
    prefixDigit A B n n 1 1 r =
    ∑ x ∈ range (A+1), ∑ w ∈ range (B+1),
      if x+w ≤ r then A.choose x * 4^x * B.choose w * 2^w * n.choose (r-(x+w))
      else 0 := by
  rw [prefixDigit_eq _ _ _ _ _ _ _ (le_refl _)]
  simp only [binomialPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : x+w ≤ r
  · rw [if_pos h]
    by_cases hn : r-(x+w) ≤ n
    · rw [Finset.sum_eq_single_of_mem (r-(x+w)) (mem_range.mpr (by omega))]
      · simp [chooseWeight, show x+w+(r-(x+w)) = r by omega, mul_assoc]
      · intro j _ hj
        simp [show x+w+j ≠ r by omega, show r ≠ x+w+j by omega]
    · rw [Nat.choose_eq_zero_of_lt (show n < r-(x+w) by omega), mul_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      simp [show x+w+j ≠ r by omega, show r ≠ x+w+j by omega]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    simp [show x+w+j ≠ r by omega, show r ≠ x+w+j by omega]

theorem digitPicks_eq (N g m r : ℕ) : digitPicks N g m r = picks N g m r := by
  simp only [digitPicks, mix_coeff, picks]

def wordFirst (q : ℕ) (s : Marked) :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  tabulateB (fun r => emitB (k,i,s.one,r)
    (digitPicks N (s.base.two+s.base.three) (s.two+s.three) r)) (N+1)

def wordNext (x : FourCounts) :=
  let (k,i,f,r) := x
  tabulateB (fun n => tabulateB (fun a =>
    emitB (k,n,r-n+a,i-a) (fastChoose r n * digitPicks i i f a)) (i+1)) (r+1)

theorem wordFirst_eq (q : ℕ) : wordFirst q = firstMix q := by
  funext s
  simp only [wordFirst, firstMix, digitPicks_eq]

theorem wordNext_eq : wordNext = fastMix := by
  funext x
  rcases x with ⟨k,i,f,r⟩
  simp only [wordNext, fastMix, digitPicks_eq]

#print axioms mix_coeff
#print axioms digitPicks_eq
#print axioms wordFirst_eq
#print axioms wordNext_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
