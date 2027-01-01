import RetainSweep2752
import RetainWalkBudget2752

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

namespace Sweep
open RetainBatch2752
abbrev Cont := Paired.Duty.Numeric.Kernel
variable {α : Type} [DecidableEq α]

def readBatch (read : Cont → α → ℕ) (plan : RetainBatch2752.Plan α) : Populations :=
  fun b F => RetainBatch2752.value (read F) (RetainBatch2752.replay plan b)

structure Sound (D : Books) (i : Fin 3) (q e t : ℕ) (read : Cont → α → ℕ)
    (plan : RetainBatch2752.Plan α) : Prop where
  units : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 →
    plan.unit b.val = advanceUnit (Event.width i) b.val q 1
  positive : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → 0 < plan.unit b.val
  emit : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → ∀ F,
    readBatch read plan b.val (ordinaryStep (Event.width i) b.val q F) +
      ingress D i q e t b F ≤
        RetainBatch2752.value (read F) (plan.emit b.val (RetainBatch2752.replay plan b.val))

theorem forward (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ)
    (read : Cont → α → ℕ) (plan : RetainBatch2752.Plan α) (ok : Sweep.Sound D i q e t read plan) :
    ForwardBound D R i q e t (scaledTable R i q (readBatch read plan)) := by
  apply naturalForward
  intro b lo hi F
  rw [← ok.units b lo hi]
  exact (ok.emit b lo hi F).trans (RetainBatch2752.replay_le plan b.val lo (ok.positive b lo hi) (read F))

theorem budget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (read : Cont → α → ℕ) (plans : Fin 3 → RetainBatch2752.Plan α) (M : Fin 3 → ℕ) (ticks : ℕ)
    (ok : ∀ i, Sweep.Sound D i (t.val+1) (S i t).1 (S i t).2 read (plans i))
    (bound : ∀ i, numerator D gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
      RetainBatch2752.value (read (terminal gridUnit i (t.val+1) false)) (RetainBatch2752.replay (plans i) 7) ≤ M i)
    (hU : 0 < walkUnit (t.val+1))
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
      ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 :=
  walkBudget D S t ht (fun i => readBatch read (plans i)) M ticks
    (fun i => forward D gridUnit i _ _ _ read (plans i) (ok i)) bound hU check

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
