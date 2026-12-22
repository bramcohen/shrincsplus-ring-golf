import Uniform2754LightSleepChord

/-! UNTESTED. Combine columns before rounding. High ranks and all
mask weights are independent of the cold gap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

theorem lane_chord (q h c j : ℕ) : Chord (fun g => laneCore q g h c j) := by
  intro lo x hi hx hy
  by_cases hc : 6 ≤ c
  · simp only [laneCore, if_pos hc]
    rw [show hi-lo=hi-x+(x-lo) by omega, add_mul]
  · simp only [laneCore, if_neg hc]
    have z := sleep_chord (bare c) (q-c-h) j lo x hi hx hy
    simpa only [add_mul, mul_assoc] using Nat.mul_le_mul_right (2048^(3*q+c)) z

theorem base_chord (q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D : ℕ) :
    Chord (coreBase q d m r b s p y D) := by
  intro lo x hi hx hy
  simp only [coreBase, coreRow, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
  let w := joinedGroup r q d b (laneLimit q (s+p)) m D j a
    (fun v => directRank (2^500) s v p y c) * (D.factorial * (q-s-b).descFactorial a)
  change (hi-lo)*(w*laneCore q x (D+a) c j) ≤
    (hi-x)*(w*laneCore q lo (D+a) c j) + (x-lo)*(w*laneCore q hi (D+a) c j)
  rw [mul_left_comm (hi-lo) w, mul_left_comm (hi-x) w, mul_left_comm (x-lo) w, ← mul_add]
  exact Nat.mul_le_mul_left w (lane_chord q (D+a) c j lo x hi hx hy)

#print axioms base_chord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
