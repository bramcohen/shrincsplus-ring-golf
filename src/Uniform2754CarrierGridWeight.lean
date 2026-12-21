import Uniform2754CarrierGridReceipt
import Uniform2754CarrierGridBound

/-! A dated receipt supplies a nonnegative checked rank distribution
and a bound on each coefficient after factorial normalization. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.CarrierGrid
noncomputable section
namespace Coins.Visits
set_option exponentiation.threshold 2048

theorem fact_factorial (n : ℕ) : _root_.Uniform2754.CarrierGrid.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [_root_.Uniform2754.CarrierGrid.fact,ih,Nat.factorial_succ]

theorem receipt_weight {j : Fin 11} {xs : Runs ℕ} {k d : ℕ}
    {p : ℕ → Runs Point} {w : ℕ → ℕ}
    (rows : samplesAt j.val = spread xs)
    (cols : ∀ s : Fin 16, _root_.Uniform2754.CarrierGrid.project j.val (flag (decode s)) xs = p s.val)
    (ok : Receipt (samples (some j)) k d p w) :
    ∃ W, Checked (some j) k d W ∧ ∀ i ≤ k+d, ∀ M,
      0 ≤ W i M ∧ W i M * 2^464 ≤ (priceAt (w (number.symm M).val) i : ℚ) * d.factorial := by
  obtain ⟨u,my,space,h⟩ := ok
  have e : denom (samples (some j)) k d = divisor (some j) k d * d.factorial := by
    rw [denom,fact_factorial]
    rfl
  rw [e] at space h
  have hp := Nat.mul_pos (dividePos (some j) k d) (Nat.factorial_pos d)
  obtain ⟨valid,bound⟩ := paid_grid rows cols (by decide) hp (by decide) space (by decide) h
  refine ⟨_,gridValid valid,fun i hi M => ?_⟩
  have t := bound i hi M
  rw [indexed_prices k d w i hi M] at t
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using normalized_le t

#print axioms receipt_weight
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
