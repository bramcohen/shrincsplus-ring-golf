import Uniform2752ReaderSchedule

/-! The actual address permutation for every schedule.
See ReaderMeasureSpace2752, Chain complement stability. -/
namespace Uniform2752.Reader.Schedule.Sched
open Uniform2752.Reader.Place
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

variable {D A : Type} [DecidableEq D] (s : Sched D A) (x : D → A)

def turn (k : ℕ) := Equiv.swap (s.tp k (s.placeUpTo s.n x)) (s.d0 k)

theorem turn_class (k : ℕ) (hk : k < s.n) (q : D) (hq : s.cls q = some k) :
    s.cls (s.turn x k q) = some k := by
  unfold turn
  by_cases a : q = s.tp k (s.placeUpTo s.n x)
  · rw [a,Equiv.swap_apply_left,s.hd0 k hk]
  by_cases b : q = s.d0 k
  · rw [b,Equiv.swap_apply_right,s.htp k hk]
  rw [Equiv.swap_apply_of_ne_of_ne a b,hq]

def move (q : D) : D :=
  match s.cls q with
  | none => q
  | some k => if k < s.n then s.turn x k q else q

theorem move_on (k : ℕ) (hk : k < s.n) (q : D) (hq : s.cls q = some k) :
    s.move x q = s.turn x k q := by
  simp [move,hq,hk]

theorem move_twice : Function.Involutive (s.move x) := by
  intro q
  cases hq : s.cls q with
  | none => simp [move,hq]
  | some k =>
    by_cases hk : k < s.n
    · rw [s.move_on x k hk q hq,s.move_on x k hk _ (s.turn_class x k hk q hq)]
      simp [turn]
    · simp [move,hq,hk]

def permutation : Equiv.Perm D :=
  ⟨s.move x,s.move x,s.move_twice x,s.move_twice x⟩

theorem distinguished (k : ℕ) (hk : k < s.n) :
    s.permutation x (s.d0 k) = s.tp k (s.placeUpTo s.n x) := by
  change s.move x (s.d0 k) = _
  rw [s.move_on x k hk _ (s.hd0 k hk),turn,Equiv.swap_apply_right]

theorem complement (k : ℕ) (hk : k < s.n) (q : D) :
    s.permutation x q ≠ s.tp k (s.placeUpTo s.n x) ↔ q ≠ s.d0 k := by
  rw [← s.distinguished x k hk,(s.permutation x).injective.ne_iff]

#print axioms turn_class
#print axioms move_on
#print axioms move_twice
#print axioms distinguished
#print axioms complement
end
end Uniform2752.Reader.Schedule.Sched
