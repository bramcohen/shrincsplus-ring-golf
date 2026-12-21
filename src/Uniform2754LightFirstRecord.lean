import Uniform2754LightFirstAggregate

/-! UNTESTED. A reduced rational record may have a different denominator
from the raw sum of multiplicities times rounded first-payment fields.
Check it by one integer cross product, without reducing the fraction. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

def firstNumerator (W : Finset Window) (count L : Window → ℕ) : ℕ :=
  ∑ w ∈ W, count w * L w

theorem firstNumerator_rat (W : Finset Window) (count L : Window → ℕ) :
    (∑ w ∈ W, ((count w : ℚ) / 2^192) * ((L w : ℚ) / 2^144)) =
      (firstNumerator W count L : ℚ) / 2^(192+144) := by
  rw [firstNumerator, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_mul, div_mul_div_comm, pow_add]

theorem firstRecord_bound {q : ℕ} {L : Window → ℕ} (src : FirstSource q L) (i : Fin 3)
    (W : Finset Window) (hw : ∀ w ∈ W, domain q w) (count : Window → ℕ)
    (x : ℕ × ℕ) (pos : 0 < x.2)
    (record : firstNumerator W count L * x.2 ≤ x.1 * 2^(192+144)) :
    (∑ w ∈ W, ((count w : ℚ) / 2^192) *
      (((∑ d, fast 5 gridUnit i q d false true w : ℕ) : ℚ) / (rowUnit gridUnit q : ℕ))) ≤
      (x.1 : ℚ) / x.2 := by
  refine le_trans (first_aggregate_rat src i W hw (fun w => (count w : ℚ) / 2^192)
    (fun _ _ => by positivity)) ?_
  rw [firstNumerator_rat, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast record

#print axioms firstRecord_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
