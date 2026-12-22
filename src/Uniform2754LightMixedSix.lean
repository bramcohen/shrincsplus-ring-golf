import Uniform2754LightMixedLoads
import Uniform2754LightThreeRows

/-! UNTESTED. `mixed_checked_of_mirrors` with its `three` premise replaced by the reduced checks of
`three_checked_of_six`: the rows b < 6 of load three, its neutral stage-six price, and the neutral
bases `base 2 i 0 g j = S`. The later loads keep the mirror premise. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace BankLoad

theorem mixed_checked_of_six (cuts : Thresholds) (depth : ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ)
    (neutral : ∀ i : Fin 3, ∀ g, ∀ j < 4, base 2 i 0 g j = S)
    (lt : ∀ b < 6, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (six : ∀ i : Fin 3,
      leastUnit
        (prefixAmount 3 (((FittedLoad.three (base 2)).inputs 2).ordinary i 5)
          (((FittedLoad.three (base 2)).inputs 2).wild i 5) (threeInterior (Event.width i)),
          2^192 * advanceUnit (Event.width i) 6 3 (H 3)) (billWeight 2 i.val) (stagePair 6)
        ≤ rows 2 6 i.val)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ∃ (d : ℕ) (M : BankLoad), packed t d (base t) = M ∧
        (((({ M with cuts := if t.val ≤ 18 then settingsAt t else cuts } : BankLoad).load t).inputs t).bill t b i).2 ≤
          rows t b i) :
    ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i :=
  mixed_checked_of_mirrors cuts depth base rows
    (FittedLoad.three_checked_of_six (base 2) rows neutral lt six) later

#print axioms mixed_checked_of_six
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
