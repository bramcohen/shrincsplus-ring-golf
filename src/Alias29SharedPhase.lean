import Alias29EnvelopeSum
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
theorem uniformSame (u v q d : ℕ) (hd : d ≤ 9) : Integer.uniform u q d = Integer.uniform v q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Integer.uniform,Integer.uniform,ih (by omega)]
    have h : Integer.start u (10-d) = Integer.start v (10-d) := by
      unfold Integer.start; split_ifs <;> omega
    funext k
    unfold Integer.broad
    rw [h]
theorem phaseSame (u v q d : ℕ) (hd : d ≤ 9) : Integer.phase u q d = Integer.phase v q d := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [Integer.phase,Integer.phase]
    simp only [Integer.firstWidth,if_neg (show ¬10-d≤1 by omega),if_neg (show ¬11-d≤1 by omega)]
theorem futureSame (u q b : ℕ) :
    price (Integer.firstWidth u b) q (b+1) = price u q (b+1) := by
  by_cases h : b≤1
  · simp [Integer.firstWidth,h]
  funext s i
  unfold price precise envelope
  rw [phaseSame _ u q _ (by omega),uniformSame _ u q _ (by omega)]
theorem nextMemo (u q b : ℕ) :
    Integer.uniform (Integer.firstWidth u (b+1)) q (10-b) = Integer.uniform u q (10-b) := by
  by_cases h : b+1≤1
  · simp [Integer.firstWidth,h]
  exact uniformSame _ _ _ _ (by omega)
#print axioms futureSame
end
end Short2755.Primary.RootGame.Alias29.Reentry
