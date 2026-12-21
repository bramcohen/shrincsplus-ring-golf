import Uniform2754IncompleteD1FifthStep
import Uniform2754IncompleteD1JumpState

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def fifthWaiting (c i : ℕ) : State := ⟨i,c+2,true,8,7,{}⟩

theorem fifthBlock {r : Row} (lo : 4 < r.last) (hi : r.last < 8) : r.block = 4 := by
  rw [Row.block,show r.last/4 = 1 by omega]

theorem fifthStart {r : Row} (lo : 4 < r.last) (hi : r.last < 8) : r.start = 0 := by
  rw [Row.start,fifthBlock lo hi]
  split <;> rfl

theorem fifthReset {r : Row} (lo : 4 < r.last) (hi : r.last < 8) (c i : ℕ) :
    (jumpOut r c i).reset r 4 = jumpOut r c i := by simp [State.reset,fifthStart lo hi]

theorem fifthOpen {r : Row} (lo : 4 < r.last) : closing r 4 = false := by
  simp [closing,lo.ne]

theorem fifthPairTarget {r : Row} (lo : 4 < r.last) (hi : r.last < 8) (c i : ℕ) :
    target r 4 (jumpOut r c i) {} (fifthPair r (jumpOut r c i) i) = fifthWaiting c i := by
  simp [target,fifthPair,jumpOut,jumpGroup,fifthStart lo hi,fifthBlock lo hi,
    fifthOpen lo,flag,updated,Marks.update,Marks.sort,fifthWaiting]

theorem fifthIdleTarget {r : Row} (lo : 4 < r.last) (hi : r.last < 8)
    (c i j : ℕ) (pos : 0 < i) :
    target r 4 (jumpOut r c i) {} (quietIdle i j) =
      quietState c j (quietBit 4 i 0 j) [] := by
  have sorted : (List.replicate i (1:ℕ)).mergeSort = List.replicate i 1 :=
    List.perm_replicate.mp (List.mergeSort_perm _ _)
  simp only [target,fifthStart lo hi,fifthBlock lo hi,fifthOpen lo,flag,jumpOut,jumpGroup,
    quietIdle,updated,quietState,quietBit,Marks.sort]
  by_cases same : j = i
  · subst j
    by_cases small : i ≤ 3
    · simp [quietActive,Marks.update,small,show ¬ i > 3 by omega,sorted,pos.ne']
    simp [quietActive,Marks.update,small,show i > 3 by omega,pos.ne']
  simp [quietActive,Marks.update,same,pos.ne']

#print axioms fifthIdleTarget
#print axioms fifthPairTarget
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
