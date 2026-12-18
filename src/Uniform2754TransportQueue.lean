import Uniform2754Menu
import Mathlib.Data.List.Nodup
namespace Uniform2754.Menu
variable {A B : Type}

structure Queue (A B : Type) where
  left : List A
  right : List B
  examined : List (A × B)
  pending : List (A × B)

namespace Queue
def empty : Queue A B := ⟨[],[],[],[]⟩
def pushL (q : Queue A B) (i : A) : Queue A B :=
  {q with left := q.left ++ [i], pending := q.pending ++ q.right.map (Prod.mk i)}
def pushR (q : Queue A B) (j : B) : Queue A B :=
  {q with right := q.right ++ [j], pending := q.pending ++ q.left.map (fun i => (i,j))}
def pop (q : Queue A B) : Queue A B :=
  {q with examined := q.examined ++ q.pending.take 1, pending := q.pending.drop 1}
def all (q : Queue A B) := q.examined ++ q.pending
structure Valid (q : Queue A B) : Prop where
  l : q.left.Nodup
  r : q.right.Nodup
  once : q.all.Nodup
  pairs : ∀ i j, (i,j) ∈ q.all ↔ i ∈ q.left ∧ j ∈ q.right

theorem start : (empty : Queue A B).Valid := by
  constructor <;> simp [empty,all]

variable {q : Queue A B}
theorem Valid.pop (h : q.Valid) : q.pop.Valid := by
  have eq : q.pop.all = q.all := by simp only [all,Queue.pop,List.append_assoc,List.take_append_drop]
  exact ⟨h.l,h.r,eq.symm ▸ h.once,fun i j => by rw [eq]; exact h.pairs i j⟩

theorem Valid.pushL (h : q.Valid) {i : A} (hi : i ∉ q.left) : (q.pushL i).Valid := by
  have eq : (q.pushL i).all = q.all ++ q.right.map (Prod.mk i) := by simp [Queue.pushL,all]
  constructor
  · change (q.left ++ [i]).Nodup
    rw [List.nodup_append_comm]
    simpa using And.intro hi h.l
  · exact h.r
  · rw [eq]
    apply h.once.append (h.r.map (fun x y e => congrArg Prod.snd e))
    intro p hp hh
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
    exact hi ((h.pairs _ _).mp hp).1
  · intro a b
    rw [eq,List.mem_append,h.pairs]
    simp [Queue.pushL,or_and_right,eq_comm,and_comm]

theorem Valid.pushR (h : q.Valid) {j : B} (hj : j ∉ q.right) : (q.pushR j).Valid := by
  have eq : (q.pushR j).all = q.all ++ q.left.map (fun i => (i,j)) := by simp [Queue.pushR,all]
  constructor
  · exact h.l
  · change (q.right ++ [j]).Nodup
    rw [List.nodup_append_comm]
    simpa using And.intro hj h.r
  · rw [eq]
    apply h.once.append (h.l.map (fun x y e => congrArg Prod.fst e))
    intro p hp hh
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact hj ((h.pairs _ _).mp hp).2
  · intro a b
    rw [eq,List.mem_append,h.pairs]
    simp [Queue.pushR,and_or_left,eq_comm,and_comm]

inductive Reach : Queue A B → Prop where
  | nil : Reach empty
  | left {q : Queue A B} {i : A} : Reach q → q.pending = [] → i ∉ q.left → Reach (q.pushL i)
  | right {q : Queue A B} {j : B} : Reach q → q.pending = [] → j ∉ q.right → Reach (q.pushR j)
  | next {q : Queue A B} : Reach q → q.pending ≠ [] → Reach q.pop

theorem Reach.valid (h : Reach q) : q.Valid := by
  induction h with
  | nil => exact start
  | left _ _ f ih => exact ih.pushL f
  | right _ _ f ih => exact ih.pushR f
  | next _ _ ih => exact ih.pop
#print axioms Reach.valid
end Queue
end Uniform2754.Menu
