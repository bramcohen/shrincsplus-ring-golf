import SourceMaskPrice2752

/-! SourceLean2752.md, Exact integer contraction before polynomial packing. -/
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

def bill (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), ∑ v,
        peak (fun t => D v j b t c) b *
          ((cellNat (raw q d m v (k+n) j b p) q (k+n) j b c p l : ℚ) /
            2^(cellShift q (k+n-j) p))
  else 0

theorem bill_eq (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) (h : k+n+b+p+l ≤ q) :
    pairBillP roundedPrices q d m A D k n b p l / 2048^p = bill q d m A D k n b p l := by
  unfold pairBillP bill
  split_ifs
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_div_assoc,Finset.sum_div]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
    intro c hc
    exact rear_eq _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj))
      (Nat.lt_succ_iff.mp (mem_range.mp hc)) (by omega) (by omega)
  · exact zero_div _

def grouped (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      bill q d m A D k n b (r-n+a-b) (i-a)

theorem grouped_eq (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (hs : s.base.lit+s.base.one ≤ q) :
    pairGroupedP roundedPrices q d A D s = grouped q d A D s := by
  dsimp only [pairGroupedP,grouped]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r hr => ?_
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro n hn
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro a ha
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro b hb
  simp only [mem_range] at hr hn ha hb
  rw [mul_div_assoc]
  refine congrArg₂ (· * ·) rfl (bill_eq _ _ _ _ _ _ _ _ _ _ ?_)
  omega

#print axioms bill_eq
#print axioms grouped_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
