import Uniform2754LightGroupDot

/-! UNTESTED. Certify shared mask digits by product coefficients.
The denominator is common to the zero and positive due cases. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
noncomputable section
set_option maxHeartbeats 2400000

def groupCoefficient (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m v : Finset (Fin 4))
    (D j a : ℕ) : ℚ :=
  let raw := if r = 0 then MenuDP.actualRaw else groupRaw r
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ k ∈ range (q+1),
    ((raw.expand.P q d (q-b) m B k) *
      (raw.expand.T q d lim v B a k)).coeff ((q+1)*D+j)

theorem groupCoefficient_eq (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m v : Finset (Fin 4))
    (D j a : ℕ) (ha : D+a ≤ q) (hj : j ≤ q) :
    groupCoefficient r q d b lim m v D j a =
      ((if r = 0 then integerGroup q d b lim m v D j a
        else integerGroupG r q d b lim m v D j a : ℕ) : ℚ) /
          (MenuDP.factor q 0 * MenuDP.factor q a) := by
  by_cases h : r = 0
  · simp only [groupCoefficient, if_pos h]
    exact integerGroupEq q d b lim m v D j a ha hj
  · simp only [groupCoefficient, if_neg h]
    exact integerGroupEqG r q d b lim m v D j a ha hj

theorem groupDigitsBound_of_coeff (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m : Finset (Fin 4))
    (G : GroupDigits) (bound : ∀ v D j a, D ≤ b → D+a ≤ q → j ≤ q →
      groupCoefficient r q d b lim m v D j a ≤
        (G v D j a : ℚ) / (MenuDP.factor q 0 * MenuDP.factor q a)) :
    GroupDigitsBound r q d b lim m G := by
  intro v D j a hd ha hj
  have h := bound v D j a hd ha hj
  rw [groupCoefficient_eq r q d b lim m v D j a ha hj] at h
  have pos := mul_pos (MenuDP.factorOk q 0) (MenuDP.factorOk q a)
  exact (Nat.cast_le (α := ℚ)).mp ((div_le_div_iff_of_pos_right pos).mp h)

#print axioms groupDigitsBound_of_coeff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
