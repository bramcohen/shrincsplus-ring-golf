import Uniform2754CarrierGridPaid
import Uniform2754CarrierGridPrices

/-! Recover rational rank inequalities from the verified integer
columns. The scale and final vector can be either terminal or dated. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.CarrierGrid _root_.Alias29.Radix
noncomputable section
namespace Coins.Visits
set_option exponentiation.threshold 2048

theorem normalized_le {x : Source} {k d a : ℕ} {u : Cells} {i : ℕ} {M : Set4} {y : ℕ}
    (ok : a * u i M ≤ divisor x k d * d.factorial * y) :
    0 ≤ normalized x k d u i M ∧
    normalized x k d u i M * a ≤ (y : ℚ) * d.factorial := by
  have hp : 0 < (divisor x k d : ℚ) := Nat.cast_pos.mpr (dividePos x k d)
  unfold normalized
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  have h := (Nat.cast_le (α:=ℚ)).mpr ok
  simp only [Nat.cast_mul] at h
  exact (show (u i M : ℚ) * a = a * (u i M : ℚ) by ring).trans_le
    (h.trans_eq (by ring))

theorem indexed_prices (k d : ℕ) (w : ℕ → ℕ) (i : ℕ) (hi : i ≤ k+d) (M : Set4) :
    indexed 1664 (fun s => prices (k+d+1) (w s)) i M =
      priceAt (w (number.symm M).val) i :=
  prices_unpack _ _ _ (Nat.lt_succ_of_le hi)

#print axioms normalized_le
#print axioms indexed_prices
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
