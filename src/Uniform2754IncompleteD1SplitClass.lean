import Uniform2754IncompleteD1RankOrder
import Uniform2754LatePrefixNested

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem splitClass {m : Marks} {l : List ℕ} (h : m ∈ splitMarks l) :
    (m.active ++ m.retired).Perm l ∧
      (l.length ≤ m.active.length → m.active = l ∧ m.retired = []) := by
  induction l generalizing m with
  | nil =>
    simp only [splitMarks,List.mem_singleton] at h
    subst m
    simp
  | cons x xs ih =>
    rw [splitMarks,List.mem_flatMap] at h
    obtain ⟨v,hv,hm⟩ := h
    obtain ⟨perm,all⟩ := ih hv
    have len := perm.length_eq
    rw [List.length_append] at len
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · refine ⟨perm.cons x,?_⟩
      simp only [List.length_cons,List.cons.injEq,true_and]
      intro le
      exact all (by omega)
    · refine ⟨List.perm_middle.trans (perm.cons x),?_⟩
      simp only [List.length_cons]
      intro le
      omega

theorem notOld {r : Row} {t i next w : ℕ} {s : State} (less : i ≠ s.center)
    {a : Bool} {v : Move} (mem : v ∈ activate r t s i next w a) :
    v.check ≠ Check.old := by
  unfold activate at mem
  simp only [beq_eq_false_iff_ne.mpr less,Bool.false_and,Bool.false_eq_true,if_false,
    List.append_nil] at mem
  split_ifs at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rcases mem with rfl|rfl|rfl <;> simp

theorem oldRequires {r : Row} {t i base mode : ℕ} {s : State} (early : t ≠ r.last)
    (less : i ≠ s.center) {v : Move} (mem : v ∈ moves r t s i base mode) :
    v.check ≠ Check.old := by
  unfold moves at mem
  simp only [beq_eq_false_iff_ne.mpr early,beq_eq_false_iff_ne.mpr less,Bool.false_or,
    Bool.and_false,Bool.false_eq_true,if_false,List.mem_append,List.mem_flatMap] at mem
  rcases mem with idle|⟨a,_,active⟩
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      simp
    · contradiction
  exact notOld less active

#print axioms splitClass
#print axioms oldRequires
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
