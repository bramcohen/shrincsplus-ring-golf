import Uniform2752SweepDonorActive
import Uniform2752LargeSweepFresh

/-!
# Incoming price bound (`price` hypothesis of `Donor.event_price`) for Heavy `3.1.2`

Connects `SweepTransfer.checkTurnPrice` and `SweepTransfer.checkGuardPrice`
(verified across all 624 triples in `Uniform2752SweepDonorCert{16,32,64}`) to
`Donor.physical_incoming`, `Donor.weighted_pair`, `Donor.exit_sum`, and
`SweepTransferSound.suffixTable_le_evalTransferDAG`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorPrice
open Finset Contacts LargePort.Donor
open LargePort.SweepTransfer LargePort.SweepTransferGraph LargePort.SweepTransferSound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Rational `basic(u, q, s)` matching `Uniform2754WorkerThreeEarlyRates.basic`. -/
def basicQ (u q s : ℕ) : ℚ :=
  let n := 2 ^ s
  if u * n ≤ 1024 then 0
  else
    let hits := (u * n + 2048) / 2049 - n / 2049
    max (q : ℚ) ((q * 2048 * hits : ℕ) : ℚ) / (((u - 1) * n : ℕ) : ℚ)

/-- Soundness of `checkTurnPrice`: when `u * 2^s > 1024`,
`basicQ u q s / 2048 + exits / 2048 + (x + extra) / (2048 * 2^23) ≤ Ps / 2048`. -/
theorem checkTurnPrice_sound {u q e s x Ps : ℕ} {choices : Array (Array ℕ)}
    (hu : 1 < u) (hhi : 1024 < u * 2 ^ s)
    (hok : checkTurnPrice u q e s x Ps choices = true) :
    let extra :=
      (if 10 ≤ s then 4 * (choices.getD (s - 10) #[]).getD 7 0 else 0) +
      (if 11 ≤ s then (choices.getD (s - 11) #[]).getD 7 0 else 0)
    let exits := (if 11 ≤ s then e else 0) + (if u = 16 ∧ 11 ≤ s ∧ s ≤ 14 then 2 else 0)
    basicQ u q s / 2048 + (exits : ℚ) / 2048 + ((x + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) ≤
      (Ps : ℚ) / 2048 := by
  intro extra exits
  unfold checkTurnPrice at hok
  have hnot : ¬ u * 2 ^ s ≤ 1024 := not_le.mpr hhi
  simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hok
  have hden_pos : (0 : ℚ) < (((u - 1) * 2 ^ s : ℕ) : ℚ) := by
    have : 0 < u - 1 := by omega
    positivity
  have hnat_q :
      ((max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) * 2^23 +
        (exits * 2^23 + (x + extra)) * ((u - 1) * 2 ^ s) : ℕ) : ℚ) ≤
      ((Ps * 2^23 * ((u - 1) * 2 ^ s) : ℕ) : ℚ) := by
    have heq_ex : (if 11 ≤ s then e else 0) + (if u = 16 && 11 ≤ s && s ≤ 14 then 2 else 0) = exits := by
      simp [exits, Bool.and_eq_true]
    rw [← heq_ex]
    exact_mod_cast hok
  have hbasic_le : basicQ u q s ≤
      (max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) : ℚ) /
        (((u - 1) * 2 ^ s : ℕ) : ℚ) := by
    unfold basicQ
    simp only [hnot, ↓reduceIte]
    rw [le_div_iff₀ hden_pos]
    rw [max_le_iff]
    constructor
    · have : (q * ((u - 1) * 2 ^ s) : ℚ) ≤
          (max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) : ℚ) := by
        exact_mod_cast le_max_left _ _
      simpa using this
    · rw [div_mul_cancel₀ _ hden_pos.ne']
      exact_mod_cast le_max_right _ _
  have hsum_le :
      (max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) : ℚ) /
        (((u - 1) * 2 ^ s : ℕ) : ℚ) +
      (exits : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ) ≤ (Ps : ℚ) := by
    have hmul : (0 : ℚ) < (2^23 : ℚ) * (((u - 1) * 2 ^ s : ℕ) : ℚ) := by positivity
    rw [← mul_le_mul_iff_right₀ hmul]
    have hlhs :
        ((max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) : ℚ) /
          (((u - 1) * 2 ^ s : ℕ) : ℚ) + (exits : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ)) *
          ((2^23 : ℚ) * (((u - 1) * 2 ^ s : ℕ) : ℚ)) =
        (max (q * ((u - 1) * 2 ^ s)) (q * 2048 * ((u * 2 ^ s + 2048) / 2049 - 2 ^ s / 2049)) : ℚ) * (2^23 : ℚ) +
          ((exits : ℚ) * (2^23 : ℚ) + ((x + extra : ℕ) : ℚ)) * (((u - 1) * 2 ^ s : ℕ) : ℚ) := by
      field_simp [hden_pos.ne']
    rw [hlhs]
    push_cast at hnat_q
    linarith
  have h1 : basicQ u q s + (exits : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ) ≤ (Ps : ℚ) := by
    linarith
  have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ 2048)
  have hrw : (basicQ u q s + (exits : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ)) / 2048 =
      basicQ u q s / 2048 + (exits : ℚ) / 2048 + ((x + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
    push_cast; ring
  rwa [hrw] at h2

/-- Soundness of `checkGuardPrice`:
`basicQ u q 44 / 2048 + 3*e / 2048 + (x + 10*A35 + 4*A34 + A33) / (2048 * 2^23) ≤ g / 2048`. -/
theorem checkGuardPrice_sound {u q e x g : ℕ} {choices : Array (Array ℕ)}
    (hu : 1 < u) (hok : checkGuardPrice u q e x g choices = true) :
    let extra := 10 * (choices.getD 35 #[]).getD 7 0 +
                  4 * (choices.getD 34 #[]).getD 7 0 +
                      (choices.getD 33 #[]).getD 7 0
    basicQ u q 44 / 2048 + (3 * e : ℚ) / 2048 + ((x + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) ≤
      (g : ℚ) / 2048 := by
  intro extra
  unfold checkGuardPrice at hok
  simp only [decide_eq_true_eq] at hok
  have hhi : 1024 < u * 2 ^ 44 := by
    have : 2 ^ 44 > 1024 := by decide
    nlinarith
  have hnot : ¬ u * 2 ^ 44 ≤ 1024 := not_le.mpr hhi
  have hden_pos : (0 : ℚ) < (((u - 1) * 2 ^ 44 : ℕ) : ℚ) := by
    have : 0 < u - 1 := by omega
    positivity
  have hnat_q :
      ((max (q * ((u - 1) * 2 ^ 44)) (q * 2048 * ((u * 2 ^ 44 + 2048) / 2049 - 2 ^ 44 / 2049)) * 2^23 +
        (3 * e * 2^23 + (x + extra)) * ((u - 1) * 2 ^ 44) : ℕ) : ℚ) ≤
      ((g * 2^23 * ((u - 1) * 2 ^ 44) : ℕ) : ℚ) := by
    exact_mod_cast hok
  have hbasic_le : basicQ u q 44 ≤
      (max (q * ((u - 1) * 2 ^ 44)) (q * 2048 * ((u * 2 ^ 44 + 2048) / 2049 - 2 ^ 44 / 2049)) : ℚ) /
        (((u - 1) * 2 ^ 44 : ℕ) : ℚ) := by
    unfold basicQ
    simp only [hnot, ↓reduceIte]
    rw [le_div_iff₀ hden_pos, max_le_iff]
    constructor
    · exact_mod_cast le_max_left _ _
    · rw [div_mul_cancel₀ _ hden_pos.ne']
      exact_mod_cast le_max_right _ _
  have hsum_le :
      (max (q * ((u - 1) * 2 ^ 44)) (q * 2048 * ((u * 2 ^ 44 + 2048) / 2049 - 2 ^ 44 / 2049)) : ℚ) /
        (((u - 1) * 2 ^ 44 : ℕ) : ℚ) +
      (3 * e : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ) ≤ (g : ℚ) := by
    have hmul : (0 : ℚ) < (2^23 : ℚ) * (((u - 1) * 2 ^ 44 : ℕ) : ℚ) := by positivity
    rw [← mul_le_mul_iff_right₀ hmul]
    have hlhs :
        ((max (q * ((u - 1) * 2 ^ 44)) (q * 2048 * ((u * 2 ^ 44 + 2048) / 2049 - 2 ^ 44 / 2049)) : ℚ) /
          (((u - 1) * 2 ^ 44 : ℕ) : ℚ) + (3 * e : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ)) *
          ((2^23 : ℚ) * (((u - 1) * 2 ^ 44 : ℕ) : ℚ)) =
        (max (q * ((u - 1) * 2 ^ 44)) (q * 2048 * ((u * 2 ^ 44 + 2048) / 2049 - 2 ^ 44 / 2049)) : ℚ) * (2^23 : ℚ) +
          ((3 * e : ℚ) * (2^23 : ℚ) + ((x + extra : ℕ) : ℚ)) * (((u - 1) * 2 ^ 44 : ℕ) : ℚ) := by
      field_simp [hden_pos.ne']
    rw [hlhs]
    push_cast at hnat_q
    linarith
  have h1 : basicQ u q 44 + (3 * e : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ) ≤ (g : ℚ) := by
    linarith
  have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ 2048)
  have hrw : (basicQ u q 44 + (3 * e : ℚ) + ((x + extra : ℕ) : ℚ) / (2^23 : ℚ)) / 2048 =
      basicQ u q 44 / 2048 + (3 * e : ℚ) / 2048 + ((x + extra : ℕ) : ℚ) / ((2048 * 2^23 : ℕ) : ℚ) := by
    push_cast; ring
  rwa [hrw] at h2

end
#print axioms checkTurnPrice_sound
#print axioms checkGuardPrice_sound
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorPrice
