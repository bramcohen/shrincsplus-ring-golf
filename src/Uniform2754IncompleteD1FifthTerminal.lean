import Uniform2754IncompleteD1FifthNumbers
import Uniform2754IncompleteD1TerminalBill
import Uniform2754IncompleteD1QuietEnds

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fifthRateEq (a j : ℕ) (ha : a = 2 ∨ a = 3) :
    fifthRate a j = rankPrice 5 true (if j ≤ 3 then List.replicate j a else []) := by
  rw [show fifthRate a j = rankAtKey 5 true (a * fourthKey j) from rfl,
    rankAtKeyEq (by decide)]
  apply congrArg (rankPrice 5 true)
  by_cases h : j ≤ 3
  · rw [if_pos h]
    rcases ha with rfl | rfl <;> interval_cases j <;> decide +kernel
  rw [if_neg h,fourthKey,if_neg (by omega : j ≠ 1),if_neg (by omega : j ≠ 2),
    if_neg (by omega : j ≠ 3),mul_zero]
  rfl

theorem fifthIdleMasks {r : Row} (hl : r.last = 5) (c i j : ℕ) :
    finalMasks r (quietState c j (quietBit 4 i 0 j) []) =
      if j ≤ 3 then List.replicate j (if j = i then 3 else 2) else [] := by
  rw [quietFinalMasks,hl]
  by_cases same : j = i
  · subst i
    by_cases h : j ≤ 3 <;> simp [quietActive,quietBit,h]
  by_cases h : j ≤ 3 <;> simp [quietActive,quietBit,h,same]

theorem fifthWaitMasks {r : Row} (hl : r.last = 5) (c i : ℕ) :
    finalMasks r (fifthWaiting c i) =
      if i ≤ 3 then List.replicate i 2 else [] := by
  by_cases h : i ≤ 3
  · simp [finalMasks,updated,finalIdle,fifthWaiting,Marks.update,hl,h,show ¬ i > 3 by omega]
  simp [finalMasks,updated,finalIdle,fifthWaiting,Marks.update,h,show i > 3 by omega]

theorem fifthIdleEnd {r : Row} (hl : r.last = 5) (c i j : ℕ) (hj : j ≤ 28) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) (quietState c j (quietBit 4 i 0 j) []) =
      (fifthFinal i j : ℚ) / 2^78 * (if (c,min c 1) = z then 1 else 0) := by
  let s := quietState c j (quietBit 4 i 0 j) []
  have reset : s.reset r r.last = s := by simp [State.reset,Row.start,Row.block,hl]
  have size : s.marks.active.length ≤ s.center := by
    simp only [s,quietState,quietActive]
    split <;> simp
  have cl : terminalClass s = (c,min c 1) := by simp [terminalClass,s,quietState,Nat.testBit]
  have amt : terminalUnits r s = fifthFinal i j := by
    rw [terminalUnits,rankOracleEq,fifthFinal,fifthRateEq _ _ (by split <;> simp),
      show finalMasks r s = _ from fifthIdleMasks hl c i j,hl]
    rfl
  rw [terminalStep r s _ reset size hj,cl,amt]

theorem fifthWaitEnd {r : Row} (hl : r.last = 5) (c i : ℕ) (hi : i ≤ 28) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) (fifthWaiting c i) =
      (↑(18 * fifthRate 2 i * 2^(28-i) : ℕ) : ℚ) / 2^78 *
        (if (c+2,1) = z then 1 else 0) := by
  let s := fifthWaiting c i
  have reset : s.reset r r.last = s := by simp [State.reset,Row.start,Row.block,hl]
  have size : s.marks.active.length ≤ s.center := Nat.zero_le _
  have cl : terminalClass s = (c+2,1) := by
    simp [terminalClass,s,fifthWaiting,Nat.testBit]
  have wt : terminalWeight r s = 18 := by
    simp [terminalWeight,rebate,s,fifthWaiting,flag,Row.block,hl]
  have amt : terminalUnits r s = 18 * fifthRate 2 i * 2^(28-i) := by
    rw [terminalUnits,wt,rankOracleEq,fifthRateEq _ _ (Or.inl rfl),
      show finalMasks r s = _ from fifthWaitMasks hl c i,hl]
    rfl
  rw [terminalStep r s _ reset size hi,cl,amt]

#print axioms fifthIdleEnd
#print axioms fifthWaitEnd
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
