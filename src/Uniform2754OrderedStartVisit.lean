import Uniform2754OrderedStartFiber
import Uniform2754HighSourceOwners

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open Reentry Contacts Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {I : Type} [DecidableEq I] {xs : List (Cover.Mark I)}
    {f : FrameOf} {p : Tapes I} {t : ℕ}

/-- A returning key is represented by its later mark. -/
def slot (xs : List (Cover.Mark I)) (i : I) : Cover.Mark I :=
  if h : returns xs i then h.choose else heads xs i

def depth (xs : List (Cover.Mark I)) (i : I) := (slot xs i).i

theorem slotSpec (i : I) (hi : i ∈ owners xs) :
    slot xs i ∈ xs ∧ (slot xs i).key = i := by
  unfold slot
  split
  next h => exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
  exact ⟨(headSpec i hi).1,(headSpec i hi).2.1⟩

theorem returned (e : Cover.Complete f p t 11 xs) (i : I) (h : returns xs i) :
    depth xs i = 10 := by
  obtain ⟨m,eq,lt⟩ := h.choose_spec
  have hi := owns m
  rw [eq] at hi
  rw [depth,slot,dif_pos h]
  rcases atMostTwo e le_rfl i hi _ m eq with a|a
  · rw [a] at lt
    exact (lt_irrefl _ lt).elim
  exact a.2.1

theorem atLast (e : Cover.Complete f p t 11 xs) (z : Cover.Mark I) (h : z ∈ xs) :
    z.i ≤ depth xs z.key := by
  by_cases ret : returns xs z.key
  · rw [returned e _ ret]
    have := (Cover.Band.Trail.after _ e _ h).1.1
    omega
  rw [depth,slot,dif_neg ret]
  exact le_of_not_gt fun lt => ret ⟨z,h,rfl,lt⟩

theorem bounded (e : Cover.Complete f p t 11 xs) (i : I) : depth xs i ≤ 10 := by
  by_cases hi : i ∈ owners xs
  · exact Nat.le_of_lt_succ (Cover.Band.Trail.after _ e _ (slotSpec i hi).1).1.1
  have no : ¬returns xs i := by
    rintro ⟨z,h,key,_⟩
    exact hi (key ▸ owns h)
  rw [depth,slot,dif_neg no,heads,dif_neg hi]
  exact Nat.zero_le _

theorem liveSlot (i : I) (h : 0 < depth xs i) :
    slot xs i ∈ xs.toFinset ∧ (slot xs i).key = i ∧ (slot xs i).i = depth xs i := by
  have hi : i ∈ owners xs := by
    by_contra neg
    have no : ¬returns xs i := by
      rintro ⟨z,h,key,_⟩
      exact neg (key ▸ owns h)
    rw [depth,slot,dif_neg no,heads,dif_neg neg] at h
    exact lt_irrefl 0 h
  exact ⟨List.mem_toFinset.mpr (slotSpec i hi).1,(slotSpec i hi).2,rfl⟩

#print axioms returned
#print axioms atLast
#print axioms bounded
#print axioms liveSlot
end
end Uniform2754.OrderedStart.Pivot
