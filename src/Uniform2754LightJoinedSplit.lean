import Uniform2754ChainRadiusProofJointShiftLightJoinedRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank



open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
namespace Later
/-- UNTESTED.  The threshold table the joined replay uses at load `t` (`t = 2 .. 18`). -/
def settingsAt (t : Fin 28) : Thresholds :=
  match t.val with
  | 2 => settings3
  | 3 => settings4
  | 4 => settings5
  | 5 => settings6
  | 6 => settings7
  | 7 => settings8
  | 8 => settings9
  | 9 => settings10
  | 10 => settings11
  | 11 => settings12
  | 12 => settings13
  | 13 => settings14
  | 14 => settings15
  | 15 => settings16
  | 16 => settings17
  | 17 => settings18
  | 18 => settings19
  | _ => settings3

/-- UNTESTED.  For `t = 2 .. 18` the joined load is the sum over the eight pieces `p` of the per-piece subtotal. -/
theorem joined_eq_sum (t : Fin 28) (h2 : 2 ≤ t.val) (h18 : t.val ≤ 18) :
    joined t = ∑ p ∈ range 8, subtotal grid (settingsAt t) t p := by
  obtain ⟨v, hv⟩ := t
  simp only at h2 h18
  interval_cases v <;> rfl

/-- UNTESTED.  Per-piece caps add up to a joined bound. -/
theorem joined_le_of_caps (t : Fin 28) (h2 : 2 ≤ t.val) (h18 : t.val ≤ 18) (cap : ℕ → ℚ)
    (h : ∀ p ∈ range 8, subtotal grid (settingsAt t) t p ≤ cap p) :
    joined t ≤ ∑ p ∈ range 8, cap p := by
  rw [joined_eq_sum t h2 h18]
  exact sum_le_sum h

#print axioms joined_eq_sum
#print axioms joined_le_of_caps
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
