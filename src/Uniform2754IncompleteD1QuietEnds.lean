import Uniform2754IncompleteD1QuietFlow
import Uniform2754IncompleteD1ShortState

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietFirst {r : Row} (hq : r.lanes ≤ 28) (last : r.last ≤ 3) (pos : 0 < r.last) (k j : ℕ) (hk : 0 < k) :
    firstTarget r k j = quietState k j (quietBit 0 k 0 j) [] := by
  have h : (rootState k).reset r 0 = ⟨k,k,false,0,7,{}⟩ := by
    have g : r.grouped = false := by
      simp [Row.grouped]
      omega
    simp [rootState,State.reset,State.busy,Row.start,quietBlock last,g]
  have a : r.start = 0 := by simp [Row.start,quietBlock last]
  have e := shortFirst r.width r.lanes k j hq hk
  have h' : (rootState k).reset (shortRow r.width r.lanes) 0 = ⟨k,k,false,0,7,{}⟩ := by
    simp [rootState,State.reset,State.busy,shortRow,Row.start,Row.block,Row.grouped,
      show ¬ r.lanes ≥ 29 by omega]
  have he : firstTarget r k j = shortState k j := by
    rw [←e,firstTarget,firstTarget,h,h',target,target]
    simp only [quietOpen last pos,quietFlag last (by decide : 0 ≤ 3),a,quietBlock last]
    simp [closing,flag,Row.start,Row.block,shortRow]
  rw [he]
  by_cases ok : j = k ∧ k ≤ 3
  · obtain ⟨rfl,small⟩ := ok
    simp [shortState,shortMarks,quietState,quietActive,quietBit,small]
  simp [shortState,shortMarks,quietState,quietActive,quietBit,ok]

theorem quietFinalMasks (r : Row) (c k b : ℕ) (xs : List ℕ) :
    finalMasks r (quietState c k b xs) =
      quietActive k (quietBit r.last k b k) ++ xs := by
  by_cases small : k ≤ 3
  · by_cases hb : b = 0
    · subst b
      simp [finalMasks,quietState,quietBit,quietActive,small,updated,finalIdle,Marks.update,
        show ¬ k > 3 by omega]
    simp [finalMasks,quietState,quietBit,quietActive,small,updated,finalIdle,Marks.update,
      show ¬ k > 3 by omega,hb]
  simp [finalMasks,quietState,quietBit,small,updated,finalIdle,Marks.update,show k > 3 by omega]

theorem quietFinal {r : Row} (last : r.last ≤ 3) (pos : 0 < r.last)
    (c k b : ℕ) (xs : List ℕ) (hc : 0 < c) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) (quietState c k b xs) =
      (rankPrice r.last true (quietActive k (quietBit r.last k b k) ++ xs) : ℚ) /
        2^(k+48) * (if (c,1) = z then 1 else 0) := by
  let s := quietState c k b xs
  have size : s.marks.active.length ≤ s.center := by
    simp only [s,quietState,quietActive]
    split <;> simp
  have flags : (finalTarget r s).flags = 8 := by
    unfold finalTarget target
    dsimp only
    split <;> simp [s,quietState,quietFlag last last]
  have cl : finalClass (finalTarget r s) = (c,1) := by
    rw [finalClass,highCount,flags]
    have count : (finalTarget r s).count = c := rfl
    rw [count]
    simp [Nat.testBit]
    exact hc
  rw [lastDiagonal _ _ s _ (quietReset last pos _) size,lastIdle _ _ _ rfl,payout,cl]
  unfold s
  rw [quietFinalMasks]
  rfl

#print axioms quietFinal
#print axioms quietFirst
#print axioms quietFinalMasks
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
