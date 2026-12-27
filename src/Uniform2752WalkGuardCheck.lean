import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2752WalkGuardMassClose
import Uniform2752WalkGuardSeed
import Uniform2752WalkGuardCubes

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §5 of the note Uniform2754WorkerThreeWalkGuard, the replaced statement `Reuse.Check`
(`Uniform2754ChainRadiusProofJointShiftReplayTotal.lean`: all six step tests of
`binding D (Event.width i) (t+1) (H i t).1 (H i t).2` hold for every width `i` and threshold `t`)
is proved from the four cube links `D.a = Cube16B1.data`, `D.b = Cube32B1.data`,
`D.c = Cube64B1.data`, `D.m = Cube16B7.data` (`check_of_links`), with no table check:
the cubes obey inequality (2) (`cube16B1`, `cube32B1`, `cube64B1`, `cube16B7`), the seed bound is
`seed_bound`, and `tests_all` closes the six steps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

theorem curve_cube (D : Books) (la : D.a = WarmCore.Cube16B1.data)
    (lb : D.b = WarmCore.Cube32B1.data) (lc : D.c = WarmCore.Cube64B1.data)
    (lm : D.m = WarmCore.Cube16B7.data) (u p : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) (k : ℕ)
    (hk : k ≤ 28) : WarmCore.Intake.Light.CubeAt (curve D u p) k := by
  unfold Inverse.curve
  by_cases h5 : p = 5
  · rw [if_pos h5]
    rcases hu with rfl | rfl | rfl
    · rw [if_pos rfl, la]
      exact WarmCore.Intake.Light.cube16B1 k hk
    · rw [if_neg (by decide), if_pos rfl, lb]
      exact WarmCore.Intake.Light.cube32B1 k hk
    · rw [if_neg (by decide), if_neg (by decide), lc]
      exact WarmCore.Intake.Light.cube64B1 k hk
  · rw [if_neg h5, lm]
    exact WarmCore.Intake.Light.cube16B7 k hk

theorem check_of_links (D : Books) (la : D.a = WarmCore.Cube16B1.data)
    (lb : D.b = WarmCore.Cube32B1.data) (lc : D.c = WarmCore.Cube64B1.data)
    (lm : D.m = WarmCore.Cube16B7.data) (H : Thresholds) (t : Fin 28) :
    Check D H t := by
  intro _ i
  have hu : Event.width i = 16 ∨ Event.width i = 32 ∨ Event.width i = 64 := by
    fin_cases i <;> simp [Event.width]
  simp only [List.all_eq_true, List.mem_range]
  intro j hj
  have hq : t.val + 1 ≤ 28 := by omega
  exact WarmCore.Intake.Light.tests_all (binding D (Event.width i) (t.val + 1) (H i t).1 (H i t).2)
    hq hu
    (fun j hj k hk => by
      rw [LeanBridge.stage D _ _ _ _ j hj]
      exact curve_cube D la lb lc lm _ _ hu k hk)
    (WarmCore.Intake.Light.seed_bound _ (by simp only [binding]; rcases hu with h | h | h <;> omega)
      hq) j hj

#print axioms check_of_links
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
