import Uniform2752LightCompactLate
import Uniform2752LightWarmLateTerminal
import Uniform2754LightLateDotTest
import Uniform2754LightLateOccupancy
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightCompactChecks`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. The warm flight checks and terminal from the dot cubes at the compact late setups. -/
set_option autoImplicit false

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

open _root_.Uniform2754.LightNumericBill (receiptCheckAt dotCube lateOccupancy lateDot_test lateOccupancy_eq)

/-- UNTESTED. Test `j`, `3 <= j < 6`, of the compact setup from the dot cube on the selected occupancy, by `lateDot_test`: width bound by
`fin_cases i`, load bound by hypothesis. -/
theorem compactTest_of_dot (i : Fin 3) (q : ℕ) (hq : q ≤ 28) (j : ℕ) (h3 : 3 ≤ j) (h6 : j < 6)
    (hd : dotCube (compactLate i q) j (lateOccupancy (compactLate i q) j) = true) :
    (compactLate i q).test j = true := by
  have hu : (compactLate i q).u ≤ 64 := by
    match i with
    | ⟨0, _⟩ => exact (by decide : 16 ≤ 64)
    | ⟨1, _⟩ => exact (by decide : 32 ≤ 64)
    | ⟨2, _⟩ => exact (by decide : 64 ≤ 64)
  have hq' : (compactLate i q).q ≤ 28 := by
    match i with
    | ⟨0, _⟩ => exact hq
    | ⟨1, _⟩ => exact hq
    | ⟨2, _⟩ => exact hq
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [lateOccupancy_eq _ _ h3 (by omega)] at hd
  exact lateDot_test _ hu hq' n (by omega) hd

/-- UNTESTED. The dot cubes of stages three to five on the selected occupancy at the compact setups, except `t = 19`, width sixteen,
stage three. -/
def CompactDots : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (j : ℕ), 19 ≤ t.val → 3 ≤ j → j < 6 → ¬ (t = 19 ∧ i = 0 ∧ j = 3) →
    dotCube (compactLate i (t.val + 1)) j (lateOccupancy (compactLate i (t.val + 1)) j) = true

/-- UNTESTED. The compact dot cubes give the successor stage tests `WarmRest`, through `compactTest_of_dot` and `warmTest_eq_compact`. -/
theorem warmRest_of_compact (h : CompactDots) : WarmRest := by
  intro t i n ht h3 h6 hx
  rw [warmTest_eq_compact t ht i n]
  exact compactTest_of_dot i (t.val + 1) (by have := t.isLt; omega) n h3 h6 (h t i n ht h3 h6 hx)

/-- UNTESTED. The late flight check of every late load from the compact dot cubes alone. -/
theorem warmCheck_of_compact (h : CompactDots) (t : Fin 28) (ht : 19 ≤ t.val) : Reuse.Check grid (warmCuts t) t :=
  warmCheck_of_rest (warmRest_of_compact h) t ht

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The terminal from the compact dot cubes, the receipt taken on exactly `warmRestRows` of the same dependent proof. -/
theorem terminal_of_compact_at (A : ℕ) (p : Fin 3 → ℕ → Menu) (h : CompactDots)
    (room : receiptCheckAt (A := A) (computedReceipt base warmCuts (warmRestRows base (warmRest_of_compact h)) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_rest_at (A := A) base p (warmRest_of_compact h) room

#print axioms terminal_of_compact_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

