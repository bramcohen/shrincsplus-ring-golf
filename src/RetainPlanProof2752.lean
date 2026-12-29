import RetainYoungProof2752
import RetainPlan2752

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

namespace Sweep

def config (D : Books) (i : Fin 3) (q e t : ℕ) :=
  LeanBridge.binding D (Event.width i) q e t

def fullPrice (i : Fin 3) (q : ℕ) (first : Bool) :=
  packedPrice (terminal gridUnit i q first)

theorem initial_eq (D : Books) (i : Fin 3) (q e t : ℕ) :
    RetainPacked2752.initial (config D i q e t) (fullPrice i q true) =
      numerator D gridUnit i q e t 0 := by
  rw [← evalNumerator_eq]
  simp only [RetainPacked2752.initial, packedAdd, evalNumerator, if_true, evalMarked,
    Bool.false_eq_true, if_false]
  <;> rfl

theorem unit_pos (i : Fin 3) (q b : ℕ) : 0 < advanceUnit (Event.width i) b q 1 := by
  have hw : 1 < Event.width i := by fin_cases i <;> decide +kernel
  have hd : 0 < den (Event.width i) b := by
    unfold den
    split_ifs <;> omega
  have hr : 0 < radix b := by unfold radix; split_ifs <;> omega
  unfold advanceUnit Paired.Duty.Numeric.scale
  positivity

theorem planSound (D : Books) (i : Fin 3) (q e t : ℕ) :
    Sweep.Sound D i q e t observe (RetainPacked2752.plan (config D i q e t)) :=
  youngSound D i q e t (fun b _ _ => unit_pos i q b.val)

theorem planBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (M : Fin 3 → ℕ) (ticks : ℕ)
    (bound : ∀ i, RetainPacked2752.score (config D i (t.val+1) (S i t).1 (S i t).2)
        (fullPrice i (t.val+1)) ≤ M i)
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
        ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine budget D S t ht observe
    (fun i => RetainPacked2752.plan (config D i (t.val+1) (S i t).1 (S i t).2)) M ticks
    (fun i => planSound D i _ _ _) ?_ ?_ check
  · intro i
    have h := bound i
    rw [RetainPacked2752.score, initial_eq] at h
    exact h
  · unfold walkUnit rowUnit gridUnit
    positivity

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
