import RetainWidthProof2752
import Uniform2752WalkGuardGrid
import Uniform2754LightJoinedSplit
import Uniform2754ChainRadiusProofJointShiftLightPriceThree
import Uniform2754ChainRadiusProofJointShiftLightFourOnce
import Uniform2754ChainRadiusProofJointShiftLightFiveTotal

/-! SourceLean2752.md. Direct width bounds avoid six additional
rounding ticks per receipt. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open Source2752.Terminal (refinedCap refinedSum)
open RetainRefinedCaps2752 (widthTicks)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def sourceCuts (t : Fin 28) : Thresholds :=
  if t.val ≤ 18 then settingsAt t else
  match t.val with
  | 19 => cuts20
  | 20 => cuts21
  | 21 => cuts22
  | 22 => cuts23
  | 23 => cuts24
  | 24 => cuts25
  | 25 => cuts26
  | 26 => cuts27
  | _ => cuts28

def WidthRows : Prop := ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i : Fin 3,
  widthCost (sourceCuts t) t i ≤ (widthTicks (t.val+1) i : ℚ) / 10^9

private theorem joinedMeasured (t : Fin 28) (lo : 19 ≤ t.val) :
    joined t = measured t := by
  obtain ⟨v, hv⟩ := t
  change 19 ≤ v at lo
  interval_cases v <;> rfl

theorem source_joined (rows : WidthRows) (t : Fin 28) (ht : 6 ≤ t.val+1) :
    joined t ≤ refinedCap t := by
  have structural : joined t ≤ ∑ p ∈ range 8, subtotal grid (sourceCuts t) t p := by
    by_cases low : t.val ≤ 18
    · rw [sourceCuts,if_pos low]
      exact (joined_eq_sum t (by omega) low).le
    rw [joinedMeasured t (by omega)]
    exact entire grid (sourceCuts t) t (flightUpper grid validated _ t
      (check_grid (sourceCuts t) t) (ready_grid (sourceCuts t) t))
  refine glue (sourceCuts t) t (widthTicks (t.val+1) 0) (widthTicks (t.val+1) 1)
    (widthTicks (t.val+1) 2) (RetainRefinedCaps2752.ticks (t.val+1)) (by omega)
    structural (rows t ht 0) (rows t ht 1) (rows t ht 2) ?_
  rw [RetainRefinedCaps2752.ticks,if_neg (by omega)]

theorem source_measured (rows : WidthRows) :
    (∑ t, measured t) ≤ 117578906 / 10^6 := by
  refine le_trans (b := ∑ t, refinedCap t) (sum_le_sum ?_) ?_
  · intro t _
    by_cases h : t.val+1 ≤ 2
    · simp only [measured,forwardRate,if_pos h,mul_zero,sum_const_zero,zero_mul]
      unfold refinedCap
      positivity
    by_cases hi : 6 ≤ t.val+1
    · exact (joinedBound t).trans (source_joined rows t hi)
    have small : t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases small with rfl | rfl | rfl
    · exact paidThree.trans (by decide +kernel)
    · exact paidFourOnce.trans (by decide +kernel)
    · exact FiveCandidate.paidFive.trans (by decide +kernel)
  · rw [refinedSum]
    norm_num

theorem source_walk (rows : WidthRows) :
    dutyPrice (naturalDeck gridUnit) ≤ 117578906 / 10^6 :=
  measuredBound.trans (source_measured rows)

#print axioms joinedMeasured
#print axioms source_joined
#print axioms source_measured
#print axioms source_walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752
