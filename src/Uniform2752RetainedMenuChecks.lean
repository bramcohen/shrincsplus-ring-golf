import Uniform2752RetainedSelection
import Uniform2752InteriorBandRates

/-! Integer checks for the direct choices before the first mark, the
unit fee at that mark, and the complete trees in the last eight slots.
The ratio of the fee and dated-price denominators is exactly 2^72. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

def latePeak (e j : ℕ) (b : Bool) (s : ℕ) :=
  firstWindow (dated e j b) (s+1) (44-s)

def preCheck (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  let u := dated e j b s * 2^72
  let v := dated e j b (s+1) * 2^72
  let h := (price e j b).price s
  decide (u + v ≤ h ∧ u * 2^25 ≤ h * donor e j b s 0 ∧ v * 2^25 ≤ h * donor e j b s 1)

def lateCheck (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  let r := latePeak e j b s
  decide (0 < r ∧ r ≤ 65536 ∧
    (dated e j b s + dated e j b (s+1)) * 2^72 +
      Uniform2752InteriorBandRates.complete (2^88) 65536 (44-s) r ≤ (price e j b).price s)

def sideCheck (e j : ℕ) (b : Bool) : Bool :=
  decide ((price e j b).price j = 2^88) &&
    (List.range j).all (preCheck e j b) &&
    (List.range 8).all (fun i => lateCheck e j b (36+i))

def sideBucket (e : ℕ) : Bool :=
  (List.range 36).all fun j =>
    sideCheck e j false && (decide (j < 4) || sideCheck e j true)

theorem sideBucket1 : sideBucket 1 = true := by decide +kernel
theorem sideBucket2 : sideBucket 2 = true := by decide +kernel
theorem sideBucket3 : sideBucket 3 = true := by decide +kernel
theorem sideBucket4 : sideBucket 4 = true := by decide +kernel
theorem sideBucket5 : sideBucket 5 = true := by decide +kernel
theorem sideBucket8 : sideBucket 8 = true := by decide +kernel
theorem sideBucket13 : sideBucket 13 = true := by decide +kernel
theorem sideBucket20 : sideBucket 20 = true := by decide +kernel
theorem sideBucket33 : sideBucket 33 = true := by decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
