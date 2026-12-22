import Uniform2754T2Sources

/-! UNTESTED. Round a signed-exponent first-payment field upward at
144 fractional bits. All comparisons use natural numbers. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

def firstField (m : ℕ) (e : ℤ) : ℕ :=
  if 0 ≤ e+144 then m * 2^(e+144).toNat
  else (m + 2^(-(e+144)).toNat - 1) / 2^(-(e+144)).toNat

theorem firstField_le_iff (m : ℕ) (e : ℤ) (v : ℕ) :
    firstField m e ≤ v ↔ m * 2^(e+144).toNat ≤ v * 2^(-(e+144)).toNat := by
  unfold firstField
  split
  · have hz : (-(e+144)).toNat = 0 := by omega
    rw [hz, pow_zero, mul_one]
  · have hz : (e+144).toNat = 0 := by omega
    rw [hz, pow_zero, mul_one, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity),
      Nat.succ_mul]
    have hd : 0 < (2:ℕ)^(-(e+144)).toNat := by positivity
    omega

theorem firstField_bound (m : ℕ) (e : ℤ) :
    m * 2^(e+144).toNat ≤ firstField m e * 2^(-(e+144)).toNat :=
  (firstField_le_iff m e _).mp le_rfl

theorem firstSource_of_fields (q : ℕ) (m : Window → ℕ) (e : Window → ℤ)
    (raw : ∀ (i : Fin 3) w, domain q w →
      2^144 * (∑ d, fast 5 gridUnit i q d false true w) * 2^(-(e w+144)).toNat ≤
        m w * 2^(e w+144).toNat * rowUnit gridUnit q) :
    FirstSource q (fun w => firstField (m w) (e w)) := by
  intro i w hw
  have h := (raw i w hw).trans
    (Nat.mul_le_mul_right _ (firstField_bound (m w) (e w)))
  rw [Nat.mul_right_comm (firstField (m w) (e w))] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

#print axioms firstField_le_iff
#print axioms firstSource_of_fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
