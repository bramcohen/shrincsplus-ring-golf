import Uniform2754IncompleteD1QuietReward
import Uniform2754IncompleteD1Pascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def sameMarks (n bit i : ℕ) : Marks :=
  ⟨List.replicate i bit,List.replicate (n-i) bit⟩

theorem splitSame {n bit : ℕ} {m : Marks}
    (hm : m ∈ splitMarks (List.replicate n bit)) :
    m.active.length ≤ n ∧ m = sameMarks n bit m.active.length := by
  induction n generalizing m with
  | zero =>
    simp only [List.replicate_zero,splitMarks,List.mem_singleton] at hm
    subst m
    exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,splitMarks] at hm
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hm
    obtain ⟨le,eq⟩ := ih hx
    generalize x.active.length = i at eq le
    subst x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · simp [sameMarks,List.replicate_succ,le]
    · simp [sameMarks,show n+1-i = (n-i)+1 by omega,List.replicate_succ]
      omega

def quietSplit (s : State) (bit i : ℕ) :=
  if s.marks.active = [] then ({} : Marks) else sameMarks s.center bit i

theorem splitUnique {s : State} {bit : ℕ}
    (shape : s.marks.active = [] ∨ s.marks.active = List.replicate s.center bit)
    {m : Marks} (hm : m ∈ splitMarks s.marks.active)
    {a : ℕ} (ha : a ≤ s.center - s.marks.active.length) :
    m = quietSplit s bit (a + m.active.length) := by
  unfold quietSplit
  split
  · rename_i e
    simpa [e,splitMarks] using hm
  rename_i ne
  have eq := shape.resolve_left ne
  rw [eq,List.length_replicate,Nat.sub_self] at ha
  rw [eq] at hm
  rw [Nat.eq_zero_of_le_zero ha,zero_add]
  exact (splitSame hm).2

#print axioms splitUnique
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
