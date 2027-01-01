import Uniform2752LateDirectLow
import LateDirectSixFees

/-! # Verified `q = 6` direct bounds via `Uniform2752LateDirectLow` (C2 part 2) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low

set_option maxHeartbeats 250000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000

private theorem check_n6_16 : directFee 0 5 (lowNum 16 6) ≤ (Six.ticks 0 5 : ℚ) := by decide +kernel
private theorem check_n6_32 : directFee 1 5 (lowNum 32 6) ≤ (Six.ticks 1 5 : ℚ) := by decide +kernel
private theorem check_n6_64 : directFee 2 5 (lowNum 64 6) ≤ (Six.ticks 2 5 : ℚ) := by decide +kernel

theorem low_6 (k : Fin 3) :
    acrossDates direct k 5 ≤ (Six.ticks k 5 : ℚ) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
    have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hk with rfl | rfl | rfl
  · exact (lowDirect_le 0 5 _ le_rfl).trans check_n6_16
  · exact (lowDirect_le 1 5 _ le_rfl).trans check_n6_32
  · exact (lowDirect_le 2 5 _ le_rfl).trans check_n6_64

#print axioms low_6
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low
