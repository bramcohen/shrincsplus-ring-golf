import Uniform2754LightColdPacked
import Alias29Rescale

/-! UNTESTED. Certificates can provide the two packed operands directly.
The right operand stores prices in reverse order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reuse WideFinal
open _root_.Uniform2754.LightDigitDot _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2000000

private theorem stored_mod (R x n : ℕ) : x % R^n = encode R n (unpack R x) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [pow_succ, Nat.mod_mul, ih]
    simp only [encode, sum_range_succ]
    rw [_root_.Alias29.Radix.field R x n, Nat.mul_comm (R^n)]

theorem stored_cold_zero {M R X : ℕ} (hr : 0 < R) (hx : X < R^pairSize M)
    (j : ℕ) (hj : pairSize M ≤ j) : unpack R X j = 0 := by
  rw [_root_.Alias29.Radix.field, Nat.div_eq_of_lt
    (lt_of_lt_of_le hx (Nat.pow_le_pow_right hr hj)), Nat.zero_mod]

theorem pairProduct_stored (M R X Y : ℕ) (hx : X < R^pairSize M) (hy : Y < R^pairSize M) :
    pairProduct M R (unpack R X) (revPrice (pairSize M) (unpack R Y)) =
      unpack R (X*Y) (pairSize M-1) := by
  have rev : encode R (pairSize M)
      (revPrice (pairSize M) (revPrice (pairSize M) (unpack R Y))) =
      encode R (pairSize M) (unpack R Y) := by
    unfold encode
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [revPrice, if_pos hj, revPrice, if_pos (by omega),
      show pairSize M-1-(pairSize M-1-j) = j by omega]
  rw [pairProduct, rev, ← stored_mod, ← stored_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The row checks compare digits individually, with no cell products. -/
theorem dotsUpper_of_words (q : ℕ) (w : Window) (E L : ℕ) (U V : ℕ → ℕ → ℕ)
    (M R C X Y : ℕ) (hr : 0 < R) (hx : X < R^pairSize M) (hy : Y < R^pairSize M)
    (size : M = q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)
    (hp : ∀ x < pairSize M, unpack R Y x ≤ C)
    (big : (∑ x ∈ range (pairSize M), unpack R X x) * C < R)
    (cells : ∀ i < min 25 M+1, ∀ j < M-i+1,
      let x := pairOffset M i+j
      let y := pairOffset M i+(M-i+1+j)
      coldRows q 0 (WideFinal.advance w E L) 0 0 i j ≤ unpack R X x ∧
      coldRows q 2 (WideFinal.advance w E L) 0 0 i j ≤ unpack R X y ∧
      U i j ≤ revPrice (pairSize M) (unpack R Y) x ∧
      V i j ≤ revPrice (pairSize M) (unpack R Y) y) :
    dotsUpper q w E L U V ≤ unpack R (X*Y) (pairSize M-1) * (4096*23120)^(q-w.k-w.x-(E+L)) := by
  rw [← pairProduct_stored M R X Y hx hy]
  refine dotsUpper_le_packed q w E L U V M R C _ _ size (stored_cold_zero hr hx) ?_ big ?_
  · intro x h
    rw [revPrice, if_pos h]
    exact hp _ (by omega)
  · intro i hi j hj
    obtain ⟨h0, h2, hu, hv⟩ := cells i hi j hj
    exact Nat.add_le_add (Nat.mul_le_mul h0 hu) (Nat.mul_le_mul h2 hv)

#print axioms dotsUpper_of_words
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
