import Uniform2754LightRateCache

/-! UNTESTED. The rate premises of the terminals. With the empty cache `noKeep` every rate is computed from the packed
mass, so `rateTest` holds for any supplied `X` (`rates_noKeep`) and `rateData` does not read `X` (`rateData_noKeep`).
For a real cache, `rates_of_kept` reduces the obligations to one batch test per retained row. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

open _root_.Uniform2754.LightPositiveBatch (batch)


/-- Keep no cached batch: every rate is computed from the packed mass. -/
def noKeep : KeepRate := fun _ _ _ => false

theorem rateTest_noKeep (X : PositiveData) (i : Fin 3) (b r : ℕ) : rateTest noKeep X i b r = true := by
  unfold rateTest noKeep
  simp

/-- With no cache the supplied data is never read: `rateData` is the computed table for every `X`. -/
theorem rateData_noKeep (X Y : PositiveData) : rateData noKeep X = rateData noKeep Y := by
  funext r i b
  simp [rateData, noKeep]

/-- The two rate premises of the terminal hold for the no-cache choice, for any `X`. -/
theorem rates_noKeep (X : PositiveData) :
    (∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest noKeep X i b r = true) ∧
      ∀ r ≤ 28, rateTest noKeep X 0 5 r = true :=
  ⟨fun i b _ _ r _ => rateTest_noKeep X i b r, fun r _ => rateTest_noKeep X 0 5 r⟩

/-- One test per retained row: only the rows the cache keeps need a batch check. -/
theorem rateTest_of_kept (keep : KeepRate) (X : PositiveData) (i : Fin 3) (b r : ℕ)
    (ok : keep r i b = true →
      batch (den (Event.width i) b) (num (Event.width i) b) r (positiveLimit b) (X r i b) = true) :
    rateTest keep X i b r = true := by
  unfold rateTest
  by_cases h : keep r i b = true
  · rw [if_pos h]
    exact ok h
  · rw [if_neg h]

theorem rates_of_kept (keep : KeepRate) (X : PositiveData)
    (early : ∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, keep r i b = true →
      batch (den (Event.width i) b) (num (Event.width i) b) r (positiveLimit b) (X r i b) = true)
    (late : ∀ r ≤ 28, keep r 0 5 = true →
      batch (den (Event.width 0) 5) (num (Event.width 0) 5) r (positiveLimit 5) (X r 0 5) = true) :
    (∀ i b, 2 ≤ b → b ≤ 4 → ∀ r ≤ 28, rateTest keep X i b r = true) ∧
      ∀ r ≤ 28, rateTest keep X 0 5 r = true :=
  ⟨fun i b hb1 hb2 r hr => rateTest_of_kept keep X i b r (early i b hb1 hb2 r hr),
   fun r hr => rateTest_of_kept keep X 0 5 r (late r hr)⟩

#print axioms rates_noKeep
#print axioms rates_of_kept
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
