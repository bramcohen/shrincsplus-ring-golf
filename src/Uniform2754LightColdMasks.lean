import Uniform2754LightColdWords
import Uniform2754LightMaskedCheck

/-! UNTESTED. Two masks certify both word sizes and the carry budget.
The comparison uses only the supplied words, the field count and the caps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset
open _root_.Uniform2754.LightMaskedCheck _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2000000

theorem word_cap {w n X A : ℕ} (hw : 1 ≤ w) (ha : A < 2^w)
    (bits : X &&& (A * rep w n) = X) :
    X < (2^w)^n ∧ ∀ j < n, _root_.Alias29.Radix.unpack (2^w) X j ≤ A := by
  have maskEq : A * rep w n = _root_.Alias29.Radix.encode (2^w) n (fun _ => A) := by
    rw [rep_eq w n hw, ← enc_scale]
    simp only [mul_one]
  rw [maskEq] at bits
  constructor
  · calc
      X = X &&& _root_.Alias29.Radix.encode (2^w) n (fun _ => A) := bits.symm
      _ ≤ _root_.Alias29.Radix.encode (2^w) n (fun _ => A) := Nat.and_le_right
      _ < (2^w)^n := encode_lt _ _ _ (fun _ _ => ha)
  intro j hj
  have read (x y : ℕ) : _root_.Alias29.Radix.unpack (2^w) (x &&& y) j =
      (_root_.Alias29.Radix.unpack (2^w) x j &&& _root_.Alias29.Radix.unpack (2^w) y j) := by
    simp only [_root_.Alias29.Radix.field, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  have eq := congrArg (fun z => _root_.Alias29.Radix.unpack (2^w) z j) bits
  change _root_.Alias29.Radix.unpack (2^w) (X &&& _root_.Alias29.Radix.encode (2^w) n (fun _ => A)) j = _root_.Alias29.Radix.unpack (2^w) X j at eq
  rw [read, _root_.Alias29.Radix.extract _ (by positivity) n (fun _ => A)
    (fun _ _ => ha) j hj] at eq
  exact eq.symm.le.trans Nat.and_le_right

theorem pair_carry_of_masks (M w A C X Y : ℕ) (hw : 1 ≤ w) (ha : A < 2^w)
    (hc : C < 2^w) (room : pairSize M * A * C < 2^w)
    (cold : X &&& (A * rep w (pairSize M)) = X)
    (price : Y &&& (C * rep w (pairSize M)) = Y) :
    X < (2^w)^pairSize M ∧ Y < (2^w)^pairSize M ∧
      (∀ x < pairSize M, _root_.Alias29.Radix.unpack (2^w) Y x ≤ C) ∧
      (∑ x ∈ range (pairSize M), _root_.Alias29.Radix.unpack (2^w) X x) * C < 2^w := by
  obtain ⟨hx, ax⟩ := word_cap hw ha cold
  obtain ⟨hy, cy⟩ := word_cap hw hc price
  refine ⟨hx, hy, cy, lt_of_le_of_lt (Nat.mul_le_mul_right C ?_) room⟩
  calc
    _ ≤ ∑ _x ∈ range (pairSize M), A := sum_le_sum fun x h => ax x (mem_range.mp h)
    _ = pairSize M * A := by simp

#print axioms pair_carry_of_masks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
