import SourcePulse2752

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

variable (q : ℕ) (d : Fin 4) (m : Mask) (K j b p l : ℕ)

def chargeAt (c : ℕ) (v : Mask) :=
  cellNat (raw q d m v K j b p) q K j b c p l

def maskSum (c : ℕ) (W : Mask → ℕ) :=
  let T := chargeAt q d m K j b p l c
  if 5 ≤ K ∨ 6 ≤ j+b then
    W ∅ * T ∅ + (∑ v ∈ univ.erase (∅ : Mask), W v) * T {0}
  else ∑ v, W v * T v

theorem maskSum_eq (c : ℕ) (W : Mask → ℕ) :
    maskSum q d m K j b p l c W = ∑ v, W v * chargeAt q d m K j b p l c v := by
  by_cases h : 5 ≤ K ∨ 6 ≤ j+b
  · simp only [maskSum,if_pos h,Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ (mem_univ (∅ : Mask))]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
    intro v hv
    have hn : ({0} : Mask) ≠ ∅ := by simp
    simp only [chargeAt,raw,if_pos h,if_neg hn,if_neg (mem_erase.mp hv).1]
  · simp only [maskSum,if_neg h]

def rearSum (W : ℕ → Mask → ℕ) :=
  let S := range (j+b+1)
  (∑ c ∈ S.filter (fun c => c < 6), maskSum q d m K j b p l c (W c)) +
    maskSum q d m K j b p l 6 (fun v => ∑ c ∈ S.filter (fun c => ¬ c < 6), W c v)

theorem rearSum_eq (W : ℕ → Mask → ℕ) :
    rearSum q d m K j b p l W =
      ∑ c ∈ range (j+b+1), ∑ v, W c v * chargeAt q d m K j b p l c v := by
  simp only [rearSum,maskSum_eq,Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun c => c < 6)]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc,hc'⟩ := mem_filter.mp hc
  have hh : c ≤ j+b := Nat.lt_succ_iff.mp (mem_range.mp hc)
  simp only [chargeAt,pulseCell _ _ _ _ _ c _ _ (Nat.le_of_not_gt hc') hh]

#print axioms maskSum_eq
#print axioms rearSum_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
