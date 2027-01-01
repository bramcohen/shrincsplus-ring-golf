import Uniform2752LateDirectLow
import LateDirectSixFees

/-! # Verified `q ∈ {3, 4, 5}` direct bounds via `Uniform2752LateDirectLow` (C2 part 1) -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000

private theorem check_n3_16 : directFee 0 2 (lowNum 16 3) ≤ (Six.ticks 0 2 : ℚ) := by decide +kernel
private theorem check_n3_32 : directFee 1 2 (lowNum 32 3) ≤ (Six.ticks 1 2 : ℚ) := by decide +kernel
private theorem check_n3_64 : directFee 2 2 (lowNum 64 3) ≤ (Six.ticks 2 2 : ℚ) := by decide +kernel

private theorem check_n4_16 : directFee 0 3 (lowNum 16 4) ≤ (Six.ticks 0 3 : ℚ) := by decide +kernel
private theorem check_n4_32 : directFee 1 3 (lowNum 32 4) ≤ (Six.ticks 1 3 : ℚ) := by decide +kernel
private theorem check_n4_64 : directFee 2 3 (lowNum 64 4) ≤ (Six.ticks 2 3 : ℚ) := by decide +kernel

private theorem check_n5_16 : directFee 0 4 (lowNum 16 5) ≤ (Six.ticks 0 4 : ℚ) := by decide +kernel
private theorem check_n5_32 : directFee 1 4 (lowNum 32 5) ≤ (Six.ticks 1 4 : ℚ) := by decide +kernel
private theorem check_n5_64 : directFee 2 4 (lowNum 64 5) ≤ (Six.ticks 2 4 : ℚ) := by decide +kernel

theorem low_345 (k : Fin 3) (i : Fin 28) (h3 : 3 ≤ i.val + 1) (h5 : i.val + 1 ≤ 5) :
    acrossDates direct k i ≤ (Six.ticks k i : ℚ) := by
  have hi : i = 2 ∨ i = 3 ∨ i = 4 := by
    have h : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
    have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
  · exact (lowDirect_le 0 2 _ le_rfl).trans check_n3_16
  · exact (lowDirect_le 1 2 _ le_rfl).trans check_n3_32
  · exact (lowDirect_le 2 2 _ le_rfl).trans check_n3_64
  · exact (lowDirect_le 0 3 _ le_rfl).trans check_n4_16
  · exact (lowDirect_le 1 3 _ le_rfl).trans check_n4_32
  · exact (lowDirect_le 2 3 _ le_rfl).trans check_n4_64
  · exact (lowDirect_le 0 4 _ le_rfl).trans check_n5_16
  · exact (lowDirect_le 1 4 _ le_rfl).trans check_n5_32
  · exact (lowDirect_le 2 4 _ le_rfl).trans check_n5_64

#print axioms low_345
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low
