import Uniform2754IncompleteD1FinalMove
import Uniform2754IncompleteD1ExactLayer
import Uniform2754IncompleteD1FirstMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def shortRow (u q : ℕ) : Row := ⟨u,q,1⟩

def shortMarks (k j : ℕ) : Marks :=
  if j = k ∧ k ≤ 3 then ⟨List.replicate k 1,[]⟩ else {}

def shortState (k j : ℕ) : State := ⟨j,k,false,8,7,shortMarks k j⟩

theorem shortFirst (u q k j : ℕ) (hq : q ≤ 28) (pos : 0 < k) :
    firstTarget (shortRow u q) k j = shortState k j := by
  have h : (rootState k).reset (shortRow u q) 0 = ⟨k,k,false,0,7,{}⟩ := by
    simp [rootState,State.reset,State.busy,shortRow,Row.start,Row.block,Row.grouped,
      show ¬ q ≥ 29 by omega]
  have c : closing (shortRow u q) 0 = false := by rfl
  have e : flag (shortRow u q) 0 = 8 := by simp [flag,shortRow,Row.block]
  have a : (shortRow u q).start = 0 := by simp [Row.start,Row.block,shortRow]
  have b : (shortRow u q).block = 0 := by simp [Row.block,shortRow]
  rw [firstTarget,h,target]
  simp only [rootIdle,c,e,a,b,updated,bne_iff_ne.mpr pos.ne',Nat.le_refl,decide_true,
    Bool.true_and,Bool.true_or,Bool.false_or,Bool.false_eq_true,if_true,if_false,
    Nat.zero_or,Nat.add_zero,shortState,shortMarks]
  by_cases same : j = k
  · subst j
    by_cases small : k ≤ 3
    · have sorted : (List.replicate k (1:ℕ)).mergeSort = List.replicate k 1 :=
        List.perm_replicate.mp (List.mergeSort_perm _ _)
      simp [Marks.update,show ¬ k > 3 by omega,small,Marks.sort,sorted]
    · simp [Marks.update,show k > 3 by omega,small,Marks.sort]
  simp [same,Marks.update,Marks.sort]

theorem shortFinalMasks (u q k j : ℕ) :
    finalMasks (shortRow u q) (shortState k j) =
      if j ≤ 3 then List.replicate j (if j = k then 3 else 2) else [] := by
  by_cases same : j = k
  · subst j
    by_cases h : k ≤ 3
    · interval_cases k <;> simp [finalMasks,shortRow,shortState,shortMarks,updated,finalIdle,Marks.update]
    · simp [finalMasks,shortState,shortMarks,h,updated,finalIdle,Marks.update,
        show k > 3 by omega]
  by_cases h : j ≤ 3
  · simp [finalMasks,shortRow,shortState,shortMarks,h,same,updated,finalIdle,
      Marks.update,show ¬ j > 3 by omega]
  simp [finalMasks,shortState,shortMarks,h,same,updated,finalIdle,
    Marks.update,show j > 3 by omega]

theorem shortClass (u q k j : ℕ) (pos : 0 < k) :
    finalClass (finalTarget (shortRow u q) (shortState k j)) = (k,1) := by
  have flags : (finalTarget (shortRow u q) (shortState k j)).flags = 8 := by
    unfold finalTarget target
    dsimp only
    split <;> simp [shortState,flag,shortRow,Row.block]
  rw [finalClass,highCount,flags]
  have count : (finalTarget (shortRow u q) (shortState k j)).count = k := rfl
  rw [count]
  simp [Nat.testBit]
  exact pos

#print axioms shortClass
#print axioms shortFinalMasks
#print axioms shortFirst
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
