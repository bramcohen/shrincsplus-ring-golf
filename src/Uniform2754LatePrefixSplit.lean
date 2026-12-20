import Uniform2754LatePrefixFold
import Uniform2754LatePrefixThin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The list fold over marks equals the powerset fold over their distinct
lane identities, including when several lanes carry the same mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I M : Type} [DecidableEq I] [AddCommMonoid M]

def keepMark (x : ℕ) (m : Marks) : Marks := {m with active := x :: m.active}
def dropMark (x : ℕ) (m : Marks) : Marks := {m with retired := x :: m.retired}

def partitionMarks (mask : I → ℕ) (T : Finset I) : List I → Marks
  | [] => {}
  | i :: l =>
    if i ∈ T then keepMark (mask i) (partitionMarks mask T l)
    else dropMark (mask i) (partitionMarks mask T l)

theorem partition_insert (mask : I → ℕ) (T : Finset I) {i : I} {l : List I} (h : i ∉ l) :
    partitionMarks mask (insert i T) l = partitionMarks mask T l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [partitionMarks, mem_insert, Ne.symm h.1, false_or, ih h.2]

theorem split_cost (x : ℕ) (l : List Marks) (f : Marks → M) :
    ((l.flatMap fun m => [keepMark x m,dropMark x m]).map f).sum =
      (l.map fun m => f (dropMark x m) + f (keepMark x m)).sum := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    ac_rfl

theorem split_sum (mask : I → ℕ) (l : List I) (hl : l.Nodup) (f : Marks → M) :
    ((splitMarks (l.map mask)).map f).sum =
      ∑ T ∈ l.toFinset.powerset, f (partitionMarks mask T l) := by
  induction l generalizing f with
  | nil => simp only [splitMarks,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,add_zero,List.toFinset_nil,powerset_empty,sum_singleton,partitionMarks]
  | cons i l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hl
    have nm : i ∉ l.toFinset := by simpa using no
    rw [List.map_cons, splitMarks]
    change (((splitMarks (l.map mask)).flatMap fun m =>
      [keepMark (mask i) m,dropMark (mask i) m]).map f).sum = _
    rw [split_cost, ih nd, List.toFinset_cons, sum_powerset_insert nm, ←sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    have off : i ∉ T := fun h => nm (mem_powerset.mp ht h)
    simp only [partitionMarks,if_neg off,mem_insert_self,if_true,partition_insert mask T no]

#print axioms split_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
