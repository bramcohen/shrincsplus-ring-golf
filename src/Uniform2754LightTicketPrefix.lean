import Uniform2754LightTicketRecords
import Uniform2754LightRecordPrefix
import Uniform2754ChainRadiusProofJointShiftLightTop

/-! UNTESTED. Build all eight ticket records using the existing
six-column readiness proofs. Prefix column six is the first payment.
Interior tickets use the preceding columns in reverse order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000

theorem TicketRecords.of_ready (D : Books) (cuts : Thresholds) (t : Fin 28)
    (ready : Reuse.ready D cuts t) (i : Fin 3) (L : Window → ℕ) (p : ℕ → Menu)
    (x : ℕ → ℕ × ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ)
    (prefixes : ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed D (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j)
      (ordinary j) (wild j) = true)
    (first : prefixAmount (t.val+1) (ordinary 6) (wild 6) L * (x 0).2 ≤
      (x 0).1 * 2^(192+144))
    (interior : ∀ a, 1 ≤ a → a ≤ 6 →
      prefixAmount (t.val+1) (ordinary (7-a-1)) (wild (7-a-1))
        (recordPrice (Event.width i) (7-a) (t.val+1) (p (a-1))) * (x a).2 ≤
        (x a).1 * (2^192 * advanceUnit (Event.width i) (7-a) (t.val+1) (H (t.val+1))))
    (root : rootNumerator (Event.width i) (t.val+1) (p 6) * (x 7).2 ≤
      (x 7).1 * ((Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))) :
    TicketRecords D i (t.val+1) (cuts i t).1 (cuts i t).2 L p x := by
  refine ⟨?_, ?_, ?_, root⟩
  · exact (Nat.mul_le_mul_right _ (firstNumerator_prefix D i (t.val+1)
      (cuts i t).1 (cuts i t).2 L (ordinary 6) (wild 6) (prefixes 6 le_rfl))).trans first
  · intro a ha ha6
    exact ready i ⟨7-a-1, by omega⟩
  · intro a ha ha6
    have h := interiorNumerator_prefix (Event.width i) (7-a) (t.val+1) (p (a-1))
      (Reuse.prescribed D (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 (7-a-1))
      (ordinary (7-a-1)) (wild (7-a-1)) (prefixes (7-a-1) (by omega))
    exact (Nat.mul_le_mul_right _ h).trans (interior a ha ha6)

#print axioms TicketRecords.of_ready
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
