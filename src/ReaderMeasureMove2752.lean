import ReaderMeasurePermutation2752

/-! Placement reads the original array at the moved address.
See ReaderMeasureSpace2752, Chain complement stability. -/
namespace Uniform2752.Reader.Schedule.Sched
open Uniform2752.Reader.Place
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

variable {D A : Type} [DecidableEq D] (s : Sched D A) (x : D → A)

theorem true_at_step (k : ℕ) (hk : k < s.n) :
    s.tp k (s.placeUpTo s.n x) = s.tp k (s.placeUpTo k x) :=
  s.reads k hk _ _ fun d hd => s.stable k x d s.n hk.le fun j hj _ e =>
    (not_lt_of_ge hj) (hd j e)

theorem value_on (k : ℕ) (hk : k < s.n) (q : D) (hq : s.cls q = some k) :
    s.placeUpTo s.n x q = x (s.turn x k q) := by
  have later := s.stable (k+1) x q s.n hk (fun j hj _ e => by
    have : k = j := Option.some.inj (hq.symm.trans e)
    omega)
  have early : s.placeUpTo k x (s.turn x k q) = x (s.turn x k q) :=
    s.placed_off k x _ (fun j hj e => by
      have : k = j := Option.some.inj ((s.turn_class x k hk q hq).symm.trans e)
      omega)
  rw [later,placeUpTo_succ,← early,turn,s.true_at_step x k hk,step,dif_pos hk] <;> rfl

theorem placed_value (q : D) :
    s.placeUpTo s.n x q = x (s.permutation x q) := by
  change _ = x (s.move x q)
  cases h : s.cls q with
  | none =>
    rw [s.placed_off _ _ _ (fun j _ => by simp [h])]
    simp [move,h]
  | some k =>
    by_cases hk : k < s.n
    · rw [s.move_on x k hk q h]
      exact s.value_on x k hk q h
    have away (j : ℕ) (hj : j < s.n) (e : s.cls q = some j) : False :=
      hk ((Option.some.inj (h.symm.trans e)).symm ▸ hj)
    rw [s.placed_off _ _ _ away]
    simp [move,h,hk]

#print axioms true_at_step
#print axioms value_on
#print axioms placed_value
end
end Uniform2752.Reader.Schedule.Sched
