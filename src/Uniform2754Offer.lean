import Uniform2754Shortage
import Alias29SearchRates

/-! The lazy owner shortage bills fit the existing rare-event allowance.
The miss bound concerns the independent offer tape. -/
namespace Uniform2754.Offer
open Uniform2754.Shortage Alias29.SearchCost Alt131
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

theorem old_allowance (i : ℕ) (h : 4 ≤ i ∧ i ≤ 6) :
    bill (2^i) ≤ (shortage i : ℝ) := by
  obtain ⟨h₁,h₂⟩ := h
  interval_cases i
  · exact bill16.trans (by norm_num [shortage])
  · exact bill32.trans (by norm_num [shortage])
  · exact bill64.trans (by norm_num [shortage])

noncomputable def hit : ℝ := ((KH * NS 0 : ℕ) : ℝ) / 2 ^ 144

theorem missed : (1 - hit)^mF ≤ 35119825903477 / 2 ^ 64 := by
  have h₀ : 0 ≤ 1 - hit := by norm_num [hit, KH, A, NS]
  have h₁ : (1 - hit) * S ≤ (18446407632401374598 : ℕ) := by norm_num [S,hit,KH,A,NS]
  have h₂ := pwU_ge h₀ h₁ 20 mF (by decide)
  have h₃ : pwU 18446407632401374598 20 mF = 35119825903477 := by decide +kernel
  rw [h₃] at h₂
  rw [le_div_iff₀ (by positivity)]
  norm_num [S] at h₂
  norm_num
  exact h₂

theorem uniform (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) : bill u ≤ 39 / 2 ^ 36 := by
  rcases hu with rfl|rfl|rfl
  · exact bill16
  · exact bill32.trans (by norm_num)
  · exact bill64.trans (by norm_num)

theorem pre_refusal (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    bill u + (1-hit)^mF ≤ 1 / 2 ^ B 0 := by
  exact (add_le_add (uniform u hu) missed).trans (by norm_num [B])

noncomputable def refuse : ℝ := ((NX 0 - NS 0 : ℕ) : ℝ) / NX 0

theorem failure (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    bill u + (1-hit)^mF + refuse^14 ≤ (pL 0 : ℝ) ∧ (pL 0 : ℝ) ≤ 1/(2^19-1) := by
  constructor
  · simp only [pL,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]
    exact add_le_add (pre_refusal u hu) (by norm_num [refuse, NX, NS, q])
  · norm_num [pL, B, q]

#print axioms old_allowance
#print axioms failure
end Uniform2754.Offer
