import Uniform2754IncompleteD1ShortState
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

def shortKey (k j : ℕ) :=
  let a := if j = k then 3 else 2
  if j = 1 then a else if j = 2 then 17*a else if j = 3 then 273*a else 0

def shortRate (k j : ℕ) := rankAtKey 1 true (shortKey k j)

theorem shortRateEq (u q k j : ℕ) :
    shortRate k j = rankPrice 1 true (finalMasks (shortRow u q) (shortState k j)) := by
  rw [shortRate,rankAtKeyEq (by decide),shortFinalMasks]
  apply congrArg (rankPrice 1 true)
  by_cases h : j ≤ 3
  · rw [if_pos h]
    unfold shortKey
    by_cases e : j = k
    · rw [if_pos e]
      interval_cases j <;> decide +kernel
    · rw [if_neg e]
      interval_cases j <;> decide +kernel
  rw [if_neg h,shortKey,if_neg (by omega : j ≠ 1),if_neg (by omega : j ≠ 2),
    if_neg (by omega : j ≠ 3)]
  rfl

theorem shortPayout (u q k j : ℕ) (hq : q ≤ 28) (hk : 0 < k) (z : ℕ × ℕ) :
    step rankPrice (shortRow u q) 1 (payout z) (firstTarget (shortRow u q) k j) =
      (shortRate k j : ℚ) / 2^(j+48) * (if (k,1) = z then 1 else 0) := by
  have reset : (shortState k j).reset (shortRow u q) 1 = shortState k j := by
    simp [State.reset,Row.start,shortRow,Row.block]
  have size : (shortState k j).marks.active.length ≤ (shortState k j).center := by
    change (shortMarks k j).active.length ≤ j
    unfold shortMarks
    split
    · simp only [List.length_replicate]
      omega
    exact Nat.zero_le _
  rw [shortFirst _ _ _ _ hq hk]
  exact (lastDiagonal _ _ _ _ reset size).trans (by
    rw [lastIdle _ _ _ rfl,payout,shortClass _ _ _ _ hk,shortRateEq u q]; rfl)

#print axioms shortPayout
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
