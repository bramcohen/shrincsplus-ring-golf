import SourcePrefix2752
import SourceDirectRow2752
import RetainWalkBudget2752

/-! SourceLean2752.md, Prefix with no rounding of intermediate states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
namespace FoldFees
open Radius.Reuse.Later.Walk2752.Source2752 (widthDen widthTotal widthCost)

def rootUnit (k : Fin 3) (q : ℕ) := prefixUnit k q 7 * (Event.width k)^q

def rootNat (k : Fin 3) (q : ℕ) (d : Fin 4) : ℕ :=
  ∑ i ∈ range (q+1), q.choose i * ((Event.width k - 1)^(q-i) *
    (if i = 0 then 0 else
      prefixNat shelf k q (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d)
        7 ⟨⟨i,0,0,0⟩,0,0,0⟩))

theorem rootUnit_pos (k : Fin 3) (q : ℕ) : 0 < rootUnit k q := by
  have h : 0 < Event.width k := by fin_cases k <;> decide +kernel
  exact Nat.mul_pos (prefixUnit_pos k q 7) (pow_pos h _)

theorem root_eq (k : Fin 3) (q : ℕ) (d : Fin 4) :
    rootMix (Event.width k) q (fun i =>
      if i = 0 then 0 else
        let A := lanes shelf (2^500) (Event.width k)
        commonPrefix k q A (fun s =>
          (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d s : ℚ) / 2^1278)
          7 ⟨⟨i,0,0,0⟩,0,0,0⟩) =
    (rootNat k q d : ℚ) / rootUnit k q := by
  rw [rootMix,rootUnit,Nat.cast_mul,Nat.cast_pow,← div_div]
  apply congrArg (fun z : ℚ => z / (Event.width k : ℚ)^q)
  rw [rootNat,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = 0
  · simp [e]
  simp only [if_neg e,Nat.cast_mul,Nat.cast_pow,mul_div_assoc]
  rw [prefix_eq shelf k q (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d)]

def topNat (t : Fin 28) (k : Fin 3) :=
  widthTotal t k (∑ d : Fin 4, rootNat k (t.val+1) d)

theorem source_sum (t : Fin 28) :
    sourceRow t = ∑ k : Fin 3, (topNat t k : ℚ) /
      ((widthDen * rootUnit k (t.val+1) : ℕ) : ℚ) := by
  unfold sourceRow
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [root_eq,← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum]
  exact widthCost k t _ _

#print axioms rootUnit_pos
#print axioms root_eq
#print axioms source_sum
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
