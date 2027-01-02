import Uniform2752SweepSelectionCert
import Uniform2752LargeSweepActive

/-!
# Soundness of `SweepSelection` against `Donor.Markers` and `Donor.active_acquire`

Connects the `decide +kernel`-verified `ratios_ok` (`Uniform2752SweepSelectionCert`)
and `checkRootSelection` to `Donor.active_acquire` (`Uniform2752LargeSweepActive`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionSound
open Finset Contacts LargePort.Donor
open LargePort.SweepSelection LargePort.SweepSelectionCert
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Concrete finite index type for the 265 formal markers of one early root:
5 big singletons (`D`, `O`, and the 3 weight-128 markers) + 260 small markers. -/
inductive RootMarker where
  | big (i : Fin 5)
  | small (i : Fin 260)
  deriving DecidableEq

/-- Exact list of the 260 small marker weights matching `smallWeightMults`. -/
def smallWeightList : List ℕ :=
  smallWeightMults.flatMap fun (w, n) => List.replicate n w

theorem smallWeightList_length : smallWeightList.length = 260 := by decide +kernel

def rootMarkerWeight : RootMarker → ℕ
  | .big _ => 128
  | .small i => smallWeightList.getD i.val 1

/-- Check that `cumulantInt r J z d` equals `Donor.cumulant` on the remaining small weights. -/
theorem cumulantInt_eq (r : ℕ) (ws J : List ℕ) (z : ℤ) (d : ℕ)
    (hpow : ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ),
      (remPow J p : ℚ) = Donor.powerSum (ws.map fun w => (w : ℚ)) p) :
    (cumulantInt r J z d : ℚ) =
      Donor.cumulant (r : ℚ) (ws.map fun w => (w : ℚ)) (z : ℚ) d := by
  unfold cumulantInt Donor.cumulant
  rw [rawInt_eq]
  have h1 := hpow 1 (by decide)
  have h2 := hpow 2 (by decide)
  have h3 := hpow 3 (by decide)
  have h4 := hpow 4 (by decide)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat]
  rw [← h1, ← h2, ← h3, ← h4]

/-- Exact bridge from `chosenInt r J d` to `Donor.chosen` via `Donor.checked_moment`. -/
theorem chosenInt_eq_donor (r : ℕ) (ws J : List ℕ) (d : ℕ) (hd : d ≤ 4)
    (hpow : ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ),
      (remPow J p : ℚ) = Donor.powerSum (ws.map fun w => (w : ℚ)) p) :
    (chosenInt r J d : ℚ) =
      (2048 : ℚ) ^ J.length *
        Donor.chosen (r : ℚ) (Donor.ordinary (r : ℚ) (ws.map fun w => (w : ℚ)) 0)
          (J.map fun w => (w : ℚ)) d := by
  unfold chosenInt
  rw [mixedInt_eq r (fun z => cumulantInt r J z d)
      (fun z => Donor.cumulant (r : ℚ) (ws.map fun w => (w : ℚ)) z d)
      (fun z => cumulantInt_eq r ws J z d hpow) J.reverse 0]
  rw [List.length_reverse, List.map_reverse, Int.cast_zero, ← Donor.checked_moment _ _ _ d hd]

/-- Scalar inequality soundness for `checkRootSelection` in the active (`N < denom`) regime. -/
theorem checkRootSelection_active_sound
    {r d c h rho88 M : ℕ} {A one rNum rDen : List ℕ}
    (hc : 0 < c) (hlt : M + 5 * (r * 2048 ^ (d - 1) * c ^ d) < (2048 * c) ^ d)
    (hok : checkRootSelection r d c h rho88 A M one rNum rDen = true) :
    let Y : ℚ := (r : ℚ) * 2048 ^ (d - 1) * (c : ℚ) ^ d
    let N : ℚ := (M : ℚ) + 5 * Y
    0 < (M : ℚ) ∧
    Y * (2^23 : ℚ) ≤ N * (A.getD 7 0 : ℚ) ∧
    (∀ i < 7, (h : ℚ) * (one.getD i 0 : ℚ) ≤ (M : ℚ) * (A.getD i 0 : ℚ)) ∧
    (∀ k, 1 ≤ k → k ≤ d →
      ((rNum.getD (k - 1) 0 : ℚ) / (rDen.getD (k - 1) 1 : ℚ)) * ((2^23 : ℚ) * (M : ℚ)) ^ k ≤
        N * (h : ℚ) ^ k ∨ rDen.getD (k - 1) 1 = 0) ∧
    N / ((2048 : ℚ) * (c : ℚ)) ^ d ≤ (rho88 : ℚ) / (2^88 : ℚ) := by
  intro Y N
  unfold checkRootSelection at hok
  have hc0 : c ≠ 0 := hc.ne'
  have hnotle : ¬ (2048 * c) ^ d ≤ M + 5 * (r * 2048 ^ (d - 1) * c ^ d) := not_le.mpr hlt
  simp only [hc0, ↓reduceIte, hnotle, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hM, hSingle⟩, hRounded⟩, hScale⟩, hIncome⟩ := hok
  refine ⟨by exact_mod_cast hM, ?_, ?_, ?_, ?_⟩
  · have : ((r * 2048 ^ (d - 1) * c ^ d) * 2^23 : ℚ) ≤
        ((M + 5 * (r * 2048 ^ (d - 1) * c ^ d)) * A.getD 7 0 : ℚ) := by exact_mod_cast hSingle
    simpa [Y, N] using this
  · intro i hi
    have h1 := of_decide_eq_true (List.all_eq_true.mp hRounded i (List.mem_range.mpr hi))
    exact_mod_cast h1
  · intro k hk1 hkd
    by_cases hrd : rDen.getD (k - 1) 1 = 0
    · exact Or.inr hrd
    left
    have hrd_pos : (0 : ℚ) < (rDen.getD (k - 1) 1 : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hrd
    have h1 := of_decide_eq_true (List.all_eq_true.mp hScale (k - 1) (List.mem_range.mpr (by omega)))
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hrd_pos]
    have hq : ((rNum.getD (k - 1) 0 * (2^23 * M) ^ k : ℕ) : ℚ) ≤
        ((rDen.getD (k - 1) 1 * (M + 5 * (r * 2048 ^ (d - 1) * c ^ d)) * h ^ k : ℕ) : ℚ) := by
      exact_mod_cast h1
    push_cast at hq
    linarith [show (rDen.getD (k - 1) 1 : ℚ) * ((M : ℚ) + 5 * Y) * (h : ℚ) ^ k =
        N * (h : ℚ) ^ k * (rDen.getD (k - 1) 1 : ℚ) by simp [N, Y]; ring]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : (((M + 5 * (r * 2048 ^ (d - 1) * c ^ d)) * 2^88 : ℕ) : ℚ) ≤
        ((rho88 * (2048 * c) ^ d : ℕ) : ℚ) := by exact_mod_cast hIncome
    simpa [Y, N] using hq

/-- Scalar inequality soundness for `checkRootSelection` in the dropped / constant-1 regime. -/
theorem checkRootSelection_const_sound
    {r d c h rho88 M : ℕ} {A one rNum rDen : List ℕ}
    (hconst : c = 0 ∨ (2048 * c) ^ d ≤ M + 5 * (r * 2048 ^ (d - 1) * c ^ d))
    (hok : checkRootSelection r d c h rho88 A M one rNum rDen = true) :
    (1 : ℚ) ≤ (rho88 : ℚ) / (2^88 : ℚ) := by
  unfold checkRootSelection at hok
  rcases hconst with rfl | hge
  · simp only [↓reduceIte, decide_eq_true_eq] at hok
    exact (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hok)
  · by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte, decide_eq_true_eq] at hok
      exact (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hok)
    · simp only [hc0, ↓reduceIte, hge, decide_eq_true_eq] at hok
      exact (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hok)

end
#print axioms smallWeightList_length
#print axioms cumulantInt_eq
#print axioms chosenInt_eq_donor
#print axioms checkRootSelection_active_sound
#print axioms checkRootSelection_const_sound
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionSound
