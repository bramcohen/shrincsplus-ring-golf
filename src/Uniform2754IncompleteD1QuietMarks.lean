import Uniform2754IncompleteD1QuietSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def quietValue (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (bit i : ℕ) :=
  if s.center = 0 then 0 else reward p r t f s (quietMarks s (quietSplit s bit i))
    (quietIdle s.center i)

theorem quietStep {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) (last : t < r.last) (p : Price) (f : State → ℚ)
    (s source : State) (eq : source.reset r t = s) (free : s.pending = false)
    {bit : ℕ} (shape : s.marks.active = [] ∨ s.marks.active = List.replicate s.center bit) :
    step p r t f source = binomial s.center (quietValue p r t f s bit) := by
  have size : s.marks.active.length ≤ s.center := by
    rcases shape with h | h <;> simp [h]
  let n := s.center - s.marks.active.length
  have e := splitBinomial s.marks.active n (quietValue p r t f s bit)
  rw [show n + s.marks.active.length = s.center from Nat.sub_add_cancel size] at e
  rw [step_nested p r t f s source eq,←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  rw [←listBinomial]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have uniq := splitUnique shape hm (Nat.le_of_lt_succ (List.mem_range.mp ha))
  rw [quietReward lo hi ht last p s free,quietValue,←uniq]

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def quietActive (k b : ℕ) := if b = 0 then [] else List.replicate k b

def quietState (c k b : ℕ) (xs : List ℕ) : State :=
  ⟨k,c,false,8,7,⟨quietActive k b,xs⟩⟩

def quietBit (t k b i : ℕ) :=
  if i = k ∧ k ≤ 3 then b ||| 2^(t%4) else b

def quietRest (k b i : ℕ) (xs : List ℕ) := quietActive (k-i) b ++ xs

theorem quietShape (c k b : ℕ) (xs : List ℕ) :
    (quietState c k b xs).marks.active = [] ∨
      (quietState c k b xs).marks.active = List.replicate k b := by
  simp only [quietState,quietActive]
  split <;> simp

theorem quietMarksEq (c k b i : ℕ) (xs : List ℕ) (hk : 0 < k) :
    quietMarks (quietState c k b xs) (quietSplit (quietState c k b xs) b i) =
      ⟨quietActive i b,quietRest k b i xs⟩ := by
  by_cases h : b = 0
  · simp [quietState,quietMarks,quietSplit,quietActive,quietRest,h]
  have ne : List.replicate k b ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    simp at e
    omega
  simp [quietState,quietMarks,quietSplit,quietActive,quietRest,h,ne,sameMarks]

theorem quietUpdate (t c k b i : ℕ) (xs : List ℕ) (hk : 0 < k) :
    updated t (quietState c k b xs)
      (quietMarks (quietState c k b xs) (quietSplit (quietState c k b xs) b i))
      (quietIdle k i) = ⟨quietActive i (quietBit t k b i),quietRest k b i xs⟩ := by
  rw [quietMarksEq c k b i xs hk]
  by_cases same : i = k
  · subst i
    by_cases small : k ≤ 3
    · by_cases hb : b = 0
      · subst b
        simp [updated,quietIdle,quietState,Marks.update,quietActive,quietBit,small,
          show ¬ k > 3 by omega]
      simp [updated,quietIdle,quietState,Marks.update,quietActive,quietBit,small,hb,
        show ¬ k > 3 by omega]
    simp [updated,quietIdle,quietState,Marks.update,quietBit,small,show k > 3 by omega]
  simp [updated,quietIdle,Marks.update,quietBit,same]

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
