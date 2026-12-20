import Uniform2754LatePrefixSurvive
import Uniform2754LatePrefixTests

/-! Recover the test and the marked cohort from a physical action,
before adjoining any pending inner helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n} {μ : Fin n → ℕ}

def cohort (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (μ : Fin n → ℕ) (d : Check) :=
  RankAction μ (survivors k x y tr t) (active k x y tr t).card d
    ((calendar k x y tr).helpers t) (survivors k x y tr t ∪ joins k x y t (singles tr t))

theorem no_single (h : singles tr t = ∅) : (univ.filter (sends tr t)) = ∅ := by
  ext i
  have no : i ∉ singles tr t := by simp [h]
  exact iff_of_false (fun e => no (singles_iff.mpr ⟨false,(mem_filter.mp e).2⟩)) (notMem_empty _)

theorem cohort_skip (no : singles tr t = ∅) (skip : ¬groupTest k x y tr t) :
    cohort k x y tr t μ .skip := by
  unfold cohort
  simp only [calendar,if_neg skip,no_single no,no,joins,filter_empty,union_empty]
  exact .skip

theorem cohort_old (no : singles tr t = ∅) (stay : stays k x y tr t)
    (test : t = j ∨ (t < j ∧ atTime tr t = none ∧ ¬free x tr t)) :
    cohort k x y tr t μ .old := by
  have g : groupTest k x y tr t ↔ (active k x y tr t).card ≤ 3 :=
    ⟨And.left,fun e => ⟨e,test.imp_right fun h => ⟨h.1,h.2.1,h.2.2,stay⟩⟩⟩
  unfold cohort
  simp only [calendar,g,no_single no,no,joins,filter_empty,union_empty,survivors_eq.mpr stay]
  have act := RankAction.old (μ:=μ) (K:=active k x y tr t) rfl
  by_cases small : (active k x y tr t).card ≤ 3
  · simpa only [if_pos small,if_neg (not_lt.mpr small)] using act
  · simpa only [if_neg small,if_pos (lt_of_not_ge small)] using act

theorem cohort_direct (h : Legal k x y tr) (u : Fin j) (z : Bool) (e : tr u = some (.inl (i,z)))
    (clear : μ i = 0) :
    cohort k x y tr u.val μ (if z then .skip else
      if central k x y i (u.val+1) then .join else .leave) := by
  have now : atTime tr u.val = some (.inl (i,z)) := by simpa [atTime,u.isLt] using e
  have one : singles tr u.val = {i} := by
    ext a
    simp [singles_iff,now,eq_comm]
  have ng : ¬groupTest k x y tr u.val := by
    simp [groupTest,now,u.isLt.ne]
  obtain ⟨inactive,_,serve⟩ := h.single u i z e
  have off : i ∉ survivors k x y tr u.val := fun m => inactive (survivor_iff.mp m).1
  have join_one : joins k x y u.val {i} =
      if central k x y i (u.val+1) then {i} else ∅ := by
    ext a
    rw [joins,mem_filter,mem_singleton]
    split <;> simp only [mem_singleton,notMem_empty] <;> grind
  unfold cohort
  simp only [calendar,if_neg ng,one,join_one]
  cases z
  · have helper : univ.filter (sends tr u.val) = {i} := by
      ext a
      simp [sends,now,eq_comm]
    by_cases eq : central k x y i (u.val+1)
    · simpa [eq,helper] using
        (RankAction.join (K:=survivors k x y tr u.val) (k:=(active k x y tr u.val).card) i clear off)
    · simpa [eq,helper] using
        (RankAction.leave (K:=survivors k x y tr u.val) (k:=(active k x y tr u.val).card) i clear off)
  · have helper : univ.filter (sends tr u.val) = ∅ := by ext a; simp [sends,now]
    have ne : ¬central k x y i (u.val+1) := by
      intro eq
      have bad : (Event.path k x).site (u.val+1) = Sibling (Event.path k x) u.val :=
        eq.symm.trans serve
      rw [Path.follows] at bad
      exact stepDiff _ _ bad
    simp [helper,ne]
    exact .skip

#print axioms cohort_direct
#print axioms cohort_old
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
