import Uniform2754LightRecordSubtotal
import Uniform2754LightRecordCases
import Uniform2754LightRecordCeiling

/-! UNTESTED. Per-load statement of the record bridge.  For a load t with t+1 > 2, a value M below the public
subtotal sum (from `Later.entire`), ticket bounds by records x (first, interior, root), and the checked integer rows
`W i * recordBound x i p <= units (7-p) i / 10^15` with the 24-row budget, M is at most ceiling / 10^9.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open scoped Classical
noncomputable section

theorem load_le_ceiling (D : Books) (H : Thresholds) (t : Fin 28) (ht : 2 < t.val + 1) (M : ℚ)
    (hM : M ≤ ∑ p ∈ range 8, Reuse.Later.subtotal D H t p)
    (x : Fin 3 → ℕ → ℕ × ℕ)
    (h0 : ∀ i : Fin 3, ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d 0 ≤
      ((x i 0).1 : ℚ) / (x i 0).2)
    (hint : ∀ i : Fin 3, ∀ a, 1 ≤ a → a ≤ 6 →
      ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d a ≤
        ((x i a).1 : ℚ) / (x i a).2 * (4000 / 3999 * (1000 / 999) ^ (a - 1)))
    (h7 : ∀ i : Fin 3, ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d 7 ≤
      ((x i 7).1 : ℚ) / (x i 7).2 * (4000 / 3999 * (1000 / 999) ^ 6))
    (units : ℕ → ℕ → ℕ) (ceiling : ℕ)
    (rows : ∀ i : Fin 3, ∀ p < 8,
      (Load.commonPrice i t * Load.unitCap i * 10^6) * Uniform2754.LightRecordCases.recordBound x i p ≤
        (units (7-p) i.val : ℚ) / 10^15)
    (budget : ((List.range 24).map fun j => units (j/3) (j%3)).sum ≤ ceiling * 10^6) :
    M ≤ (ceiling : ℚ) / 10^9 := by
  have hR := Uniform2754.LightRecordCases.bound_of_cases
    (fun i p => ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p) x h0 hint h7
  exact (measured_le_records D H t ht M hM (Uniform2754.LightRecordCases.recordBound x) hR).trans
    (Uniform2754.LightRecordCeiling.total_le_ceiling
      (fun i p => (Load.commonPrice i t * Load.unitCap i * 10^6) * Uniform2754.LightRecordCases.recordBound x i p)
      units ceiling rows budget)

#print axioms load_le_ceiling
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
