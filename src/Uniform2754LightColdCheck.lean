import Uniform2754LightColdMasks

/-! UNTESTED. Read certificate fields by shift and mask. The price fields
are reversed. A failed size or carry check cannot certify a row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reuse WideFinal
open _root_.Uniform2754.LightMaskedCheck _root_.Uniform2754.LightDigitDot _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2400000

def coldField (b Z j : ℕ) := (Z >>> (b*j)) &&& (2^b-1)

theorem coldField_eq (b Z j : ℕ) : coldField b Z j = _root_.Alias29.Radix.unpack (2^b) Z j := by
  rw [coldField, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul,
    _root_.Alias29.Radix.field]

def coldPrice (M b Y j : ℕ) :=
  if j < pairSize M then coldField b Y (pairSize M-1-j) else 0

def coldCheck (M b A C X Y : ℕ) : Bool :=
  let N := pairSize M
  let ones := rep b N
  decide (1 ≤ b ∧ A < 2^b ∧ C < 2^b ∧ N*A*C < 2^b ∧
    X &&& (A*ones) = X ∧ Y &&& (C*ones) = Y)

theorem dotsUpper_of_check (q : ℕ) (w : Window) (E L : ℕ) (U V : ℕ → ℕ → ℕ)
    (M b A C X Y : ℕ) (ok : coldCheck M b A C X Y = true)
    (size : M = q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)
    (cells : ∀ i < min 25 M+1, ∀ j < M-i+1,
      let x := pairOffset M i+j
      let y := pairOffset M i+(M-i+1+j)
      coldRows q 0 (WideFinal.advance w E L) 0 0 i j ≤ coldField b X x ∧
      coldRows q 2 (WideFinal.advance w E L) 0 0 i j ≤ coldField b X y ∧
      U i j ≤ coldPrice M b Y x ∧ V i j ≤ coldPrice M b Y y) :
    dotsUpper q w E L U V ≤ coldField b (X*Y) (pairSize M-1) * (4096*23120)^(q-w.k-w.x-(E+L)) := by
  simp only [coldCheck, decide_eq_true_eq] at ok
  obtain ⟨hb, ha, hc, room, mx, my⟩ := ok
  obtain ⟨hx, hy, hp, big⟩ := pair_carry_of_masks M b A C X Y hb ha hc room mx my
  rw [coldField_eq]
  refine dotsUpper_of_words q w E L U V M (2^b) C X Y (by positivity) hx hy size hp big ?_
  intro i hi j hj
  simpa only [coldPrice, coldField_eq, revPrice] using cells i hi j hj

#print axioms dotsUpper_of_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
