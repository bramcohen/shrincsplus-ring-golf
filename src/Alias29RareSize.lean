import Alias29RareBound
import Alias29EdgeFuture
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem rareSize {u b q : ℕ} {z : Count} (hs : VerifiedSize u q) (hb : b<11)
    (h : soundCount q z) : rarePayment u q b z ≤ 2^246 := by
  have hm : reservePower z ≤ 6 := by unfold reservePower;unfold soundCount at h;omega
  unfold rarePayment
  suffices bound : Integer.rare u q b z.k (Integer.memo (Integer.uniform u q (10-b))) ≤ 2^240 from
    (Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide : 0<2) hm)).trans (by decide +kernel)
  by_cases e : b=0
  · subst b
    simp [Integer.rare,Integer.start,Integer.summ]
  have hk : z.k≤q := by unfold soundCount at h;omega
  have hh := (hs b (by omega) (by omega)).2 z.k hk
  rw [show 11-b=10-b+1 by omega,Integer.uniform,show 10-(10-b)=b by omega] at hh
  refine le_trans ?_ hh.le
  unfold Integer.rare Integer.broad
  dsimp only
  split
  · exact Nat.zero_le _
  simp only [Integer.summed]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro a _
  by_cases he : Integer.blocked (Integer.start u b) a c=true
  · simp [he]
  simp only [he,Bool.false_eq_true,or_false,if_false]
  split <;> omega
#print axioms rareSize
end Short2755.Primary.RootGame.Alias29.Reentry
