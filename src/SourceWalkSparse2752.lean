import SourceWalkEquality2752
import RetainCommonWidth2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open Bulk.Capped (grid)
namespace FixedUnit
open Sweep
open RetainPacked2752.Products (multiplier)

/-! SourceLean2752.md, Identification with the existing sparse evaluator. -/
variable (i : Fin 3) (q e t : ℕ)

theorem multiplier_eq (b : ℕ) : multiplier (Event.width i) q b = factor i q b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [multiplier,factor,ih]
    <;> rfl

theorem sparse_mass (hq : q ≤ 28) (b : ℕ) (hi : b ≤ 7)
    (F : Paired.Duty.Numeric.Kernel) :
    exactMass grid i q e t b F = mass i q e t b F := by
  induction b generalizing F with
  | zero => rfl
  | succ b ih =>
    by_cases z : b = 0
    · subst b
      rfl
    let j : Fin 11 := ⟨b,by omega⟩
    have lo : 1 ≤ j.val := by dsimp [j]; omega
    have up : j.val ≤ 6 := by dsimp [j]; omega
    have h := exactStep grid i q e t hq j lo up F
    rw [multiplier_eq] at h
    rw [mass,dif_pos (show 1 ≤ b ∧ b ≤ 6 by omega)]
    exact h.trans (congrArg (· + factor i q b * ingress grid i q e t j F)
      (ih (by omega) (ordinaryStep (Event.width i) b q F)))

theorem sparse_total (S : Thresholds) (l : Fin 28) :
    Terminal.exactScore S l i = total i (l.val+1) (S i l).1 (S i l).2 := by
  rw [Terminal.exactScore_eq,multiplier_eq,sparse_mass i (l.val+1) (S i l).1 (S i l).2 (by omega) 7 (by decide)]
  <;> rfl

theorem sparse_width (S : Thresholds) (l : Fin 28) :
    Walk2752.widthCost S l i =
      (widthTotal l i (Terminal.exactScore S l i) : ℚ) /
        ((widthDen * populationUnit gridUnit i (l.val+1) 1 : ℕ) : ℚ) := by
  rw [sparse_total,width_eq]

#print axioms multiplier_eq
#print axioms sparse_mass
#print axioms sparse_total
#print axioms sparse_width
end FixedUnit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
