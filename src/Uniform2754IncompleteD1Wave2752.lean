import Uniform2754IncompleteStored
import Uniform2754IncompleteTerminalRound

/-! Integer wave charges for the early cuts. See docs/reduction/D1Wave2752.md. -/
namespace Uniform2754.IncompleteRows.Wave2752
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
set_option Elab.async false

def tier : ℕ := 2^128 - 59

def roots : List ℕ :=
  [340282366920938463463374607431768211397, 312040306297756043528438546211487503557, 286142222517866327586855861304318312365, 262393574980454143267275523703833468682, 240615969168004511545033772477625056886, 220645816586670650115817656573116837877, 202333105926173297125496651828617737940, 185540276208459938995127072211809418352]

def vertex (m : ℕ) :=
  (roots.getD (m%8) 0 + 2^(m/8) - 1) / 2^(m/8)

theorem powers : ∀ m : Fin 897, tier^8 ≤ (vertex m.val)^8 * 2^m.val := by
  decide +kernel

theorem grid_le (m : ℕ) (hm : m ≤ 896) :
    Terminal.grid.up 8 (1 / 2^m) ≤ (vertex m : ℚ≥0) / tier := by
  have ht : 0 < (tier : ℚ≥0) := by exact_mod_cast (by decide : 0 < tier)
  have hi : 1 / (2:ℚ≥0)^m ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact one_le_pow₀ (by norm_num)
  have eq : Terminal.tier 8 (1 / 2^m) = tier := by
    rw [Terminal.tier, if_pos (rfl : (8:ℕ) = 8), if_pos hi, tier]
  have bound : (1:ℚ≥0) / 2^m ≤ ((vertex m : ℚ≥0) / tier)^8 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show tier^8 ≤ (vertex m)^8 * 2^m from powers ⟨m, by omega⟩)
  have good : 0 < tier := by decide
  have upper := RootGrid.upper tier good (i:=vertex m) (by decide : 0 < 8) bound
  simpa only [Terminal.grid, eq] using upper

def coeff (a e r i j : ℕ) :=
  2^(i*a+j*(a-4)) * ∑ l ∈ range (r+1),
    i.choose (r-l) * j.choose l * vertex ((4-a)*l*e)

theorem weight_le (q a e r i j : ℕ) (he : e ≤ 8) (hr : r ≤ 28) :
    waveWeight Terminal.grid q a e r i j ≤
      names q (i+j) r * (coeff a e r i j : ℚ≥0) / tier := by
  unfold waveWeight coeff
  push_cast
  rw [←mul_assoc, mul_div_assoc, Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply sum_le_sum
  intro l hl
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply grid_le
  have n : l ≤ 28 := by have := mem_range.mp hl; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le 4 a) n) he)

def scalar (q h r : ℕ) :=
  if r ≤ h ∧ h ≤ q then r.factorial * (q-r).descFactorial (h-r) * 2^(11*(28-h)) else 0

theorem scalar_eq (q h r : ℕ) (hq : q ≤ 28) :
    names q h r * 2^308 = (scalar q h r : ℚ≥0) := by
  unfold names scalar
  split
  · rename_i ok
    have e : 308 = 11*h + 11*(28-h) := by omega
    rw [e, pow_add, ←mul_assoc, div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  simp

def total (E : ℕ → ℕ → ℕ) (q a e r : ℕ) :=
  ∑ i ∈ range 30, ∑ j ∈ range 30, scalar q (i+j) r * coeff a e r i j * E i j

theorem early (W : Stored.Waves) (b : ℕ) (hb : b = 28 ∨ b = 32)
    (E : ℕ → ℕ → ℕ)
    (cap : ∀ i < 30, ∀ j < 30, W.data b i j ≤ (E i j : ℚ≥0) / 2^120)
    (q a e r : ℕ) (hq : q ≤ 28) (he : e ≤ 8) (hr : r ≤ 28) :
    wave Terminal.grid q a e r (if b = 28 then [32,28] else [32]) ≤
      (total E q a e r : ℚ≥0) / (tier * 2^428 : ℚ≥0) := by
  refine (W.checked b hb (waveWeight Terminal.grid q a e r)).trans ?_
  unfold total
  push_cast
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [Finset.sum_div]
  apply sum_le_sum
  intro j hj
  refine (mul_le_mul (weight_le q a e r i j he hr)
    (cap i (mem_range.mp hi) j (mem_range.mp hj)) zero_le zero_le).trans ?_
  rw [←scalar_eq q (i+j) r hq, show 428 = 308+120 by decide, pow_add]
  have ht : 0 < (tier : ℚ≥0) := by exact_mod_cast (by decide : 0 < tier)
  apply le_of_eq
  field_simp

#print axioms powers
#print axioms grid_le
#print axioms weight_le
#print axioms scalar_eq
#print axioms early
end
end Uniform2754.IncompleteRows.Wave2752
