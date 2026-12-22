import Uniform2754LightWarmTestJoin
import Uniform2754LightWarmFour20
import Uniform2754LightLateRows

/-! UNTESTED. The late flight check from the warm trace setup tests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

/-- UNTESTED. The flight check of every late load from the successor stage tests: tests zero to two from `warmTests`, test three of
`t = 19` at the first width from `warmFour20`, and tests three to five of the other cases from the premise `rest`. The six tests of
`List.range 6` are split at two and the single concrete case. -/
theorem warmCheck_of_rest
    (rest : ∀ (t : Fin 28) (i : Fin 3) (n : ℕ), 19 ≤ t.val → 3 ≤ n → n < 6 → ¬ (t = 19 ∧ i = 0 ∧ n = 3) →
      (traceSetup t (warmCuts t) i).test n = true)
    (t : Fin 28) (h : 19 ≤ t.val) : Reuse.Check grid (warmCuts t) t := by
  apply flight_of_trace
  intro i
  apply TraceRows.ofTests
  apply List.all_eq_true.mpr
  intro n hn
  have hn6 : n < 6 := List.mem_range.mp hn
  by_cases h2 : n ≤ 2
  · exact warmTests t h i n h2
  · by_cases hc : t = 19 ∧ i = 0 ∧ n = 3
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      exact warmFour20
    · exact rest t i n h (by omega) hn6 hc

#print axioms warmCheck_of_rest
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
