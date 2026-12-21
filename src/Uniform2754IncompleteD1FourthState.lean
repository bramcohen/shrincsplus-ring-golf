import Uniform2754IncompleteD1FourthNumbers
import Uniform2754IncompleteD1JumpState
import Uniform2754IncompleteD1FinalMove
import Uniform2754IncompleteD1ExactLayer
import Uniform2754IncompleteD1RankOracle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fourthMasks {r : Row} (hl : r.last = 4) (k i : ℕ) :
    finalMasks r (jumpOut r k i) = if i ≤ 3 then List.replicate i 1 else [] := by
  by_cases h : i ≤ 3
  · simp [finalMasks,updated,finalIdle,jumpOut,Marks.update,hl,h,show ¬ i > 3 by omega]
  simp [finalMasks,updated,finalIdle,jumpOut,Marks.update,h,show i > 3 by omega]

theorem fourthRateEq {r : Row} (hl : r.last = 4) (k i : ℕ) :
    fourthRate i = rankPrice r.last true (finalMasks r (jumpOut r k i)) := by
  rw [hl,show fourthRate i = rankAtKey 4 true (fourthKey i) by rfl,
    rankAtKeyEq (by decide),fourthMasks hl]
  apply congrArg (rankPrice 4 true)
  by_cases h : i ≤ 3
  · rw [if_pos h]
    interval_cases i <;> decide +kernel
  rw [if_neg h,fourthKey,if_neg (by omega : i ≠ 1),if_neg (by omega : i ≠ 2),
    if_neg (by omega : i ≠ 3)]
  rfl

theorem fourthClass {r : Row} (hl : r.last = 4) (k i : ℕ) :
    finalClass (finalTarget r (jumpOut r k i)) = (k,fourthLevel k i) := by
  by_cases h : i = 0
  · subst i
    simp [finalClass,finalTarget,target,jumpOut,finalIdle,highCount,fourthLevel,Nat.testBit]
  have flags : (finalTarget r (jumpOut r k i)).flags = 8 := by
    simp [finalTarget,target,finalIdle,jumpOut,flag,Row.start,Row.block,hl,h]
  rw [finalClass,highCount,flags,fourthLevel,if_neg h]
  have count : (finalTarget r (jumpOut r k i)).count = k := rfl
  simp [Nat.testBit,count]

theorem fourthPayout {r : Row} (hl : r.last = 4) (k i : ℕ) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) (jumpOut r k i) =
      (fourthRate i : ℚ) / 2^(i+48) * (if (k,fourthLevel k i) = z then 1 else 0) := by
  have reset : (jumpOut r k i).reset r r.last = jumpOut r k i := by
    simp [State.reset,Row.start,Row.block,hl]
  have size : (jumpOut r k i).marks.active.length ≤ (jumpOut r k i).center := Nat.zero_le _
  rw [lastDiagonal _ _ _ _ reset size,lastIdle _ _ _ rfl,payout,fourthClass hl,fourthRateEq hl k]
  rfl

#print axioms fourthPayout
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
