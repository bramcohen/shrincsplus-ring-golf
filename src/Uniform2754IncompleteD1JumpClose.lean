import Uniform2754IncompleteD1JumpMasks
import Uniform2754IncompleteD1JumpLeaf
import Uniform2754IncompleteD1RankOracle
import Uniform2754IncompleteD1CloseReward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem jumpRateEq {r : Row} (last : 4 ≤ r.last) (c : ℕ)
    {k b x n i : ℕ} {xs : List ℕ} (carry : QuietCarry k b x n xs)
    (hk : 0 < k) (hi : i ≤ k) :
    let s := jumpState r c k b xs
    multiplier rankPrice r 3 s (quietMarks s (quietSplit s b i)) (quietIdle k i) =
      (jumpRate k b x n i : ℚ) / 2^48 := by
  have endDate := beq_eq_false_iff_ne.mpr (show 3 ≠ r.last by omega)
  have close : closing r 3 = true := by simp [closing]
  dsimp only [multiplier]
  rw [if_pos close,endDate,markPricePerm (jumpMasks r c carry hk hi),
    ←rankAtKeyEq (by decide : 3 < 32)]
  rw [unit,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem jumpClose {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : 4 ≤ r.last) (f : State → ℚ) (c : ℕ)
    {k b x n : ℕ} {xs : List ℕ} (carry : QuietCarry k b x n xs) :
    step rankPrice r 3 f (jumpState r c k b xs) =
      if k = 0 then 0 else
        binomial k (fun i => (jumpRate k b x n i : ℚ) / 2^(k+48) * f (jumpOut r c i)) := by
  rw [quietStep lo hi (t:=3) le_rfl (by omega) rankPrice f (jumpState r c k b xs)
    (jumpState r c k b xs) (jumpReset (by decide) le_rfl _) rfl (bit:=b) (quietShape c k b xs)]
  by_cases h : k = 0
  · simp [binomial,quietValue,jumpState,quietState,h]
  rw [if_neg h]
  change binomial k _ = _
  apply sum_congr rfl
  intro i mem
  have le := Nat.le_of_lt_succ (mem_range.mp mem)
  have hk := Nat.pos_of_ne_zero h
  rw [quietValue,show (jumpState r c k b xs).center = k by rfl,if_neg h,reward,amount,
    jumpTarget last le_rfl c k b i xs hk,if_pos rfl,jumpRateEq last c carry hk le]
  change (k.choose i : ℚ) * ((↑(4:ℕ) : ℚ) / 2^(k+2) * _ * _) = _
  have scalar (v : ℚ) : (↑(4:ℕ) : ℚ) / 2^(k+2) * (v / 2^48) = v / 2^(k+48) := by
    rw [pow_add,pow_add,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
    norm_num
    ring
  rw [scalar]

#print axioms jumpClose
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
