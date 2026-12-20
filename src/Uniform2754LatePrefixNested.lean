import Uniform2754LatePrefixStep
import Mathlib.Algebra.BigOperators.Ring.List

/-! Rearrange the Bellman operator in the same order as exposure of the
survivor set and of the pending pair. Pull out binomial multiplicities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

theorem mul_list_sum (q : ℚ) (l : List ℚ) :
    q * l.sum = (l.map (q * ·)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]

theorem sum_bind {A B : Type} (l : List A) (g : A → List B) (f : B → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)

def reward (m : Marks) (v : Move) :=
  amount price r t s m v * f (target r t s m v)

theorem reward_scale (m : Marks) (w : ℕ) (v : Move) :
    reward price r t f s m (scaleMove w v) = w * reward price r t f s m v := by
  unfold reward amount
  change (↑(w*v.weight) : ℚ) / 2^v.shift * multiplier price r t s m v *
    f (target r t s m v) = _
  simp only [Nat.cast_mul,mul_div_assoc,mul_assoc]

def afterThin (split : Marks) (a : ℕ) : ℚ :=
  let m := {split with retired := split.retired ++ s.marks.retired}
  let i := a + m.active.length
  if t == r.last && i != s.center then 0 else
    ((List.range (if s.pending then 3 else 1)).map fun mode =>
      ((moves r t s i 1 mode).map (reward price r t f s m)).sum).sum

theorem moves_scale_sum (m : Marks) (i w mode : ℕ) :
    ((moves r t s i w mode).map (reward price r t f s m)).sum =
      w * ((moves r t s i 1 mode).map (reward price r t f s m)).sum := by
  have h := scale_moves r t s i w 1 mode
  rw [Nat.mul_one] at h
  rw [h,List.map_map,mul_list_sum]
  simp only [Function.comp_def,reward_scale,List.map_map]

theorem step_nested (source : State) (eq : source.reset r t = s) :
    step price r t f source =
      let anon := s.center - s.marks.active.length
      ((splitMarks s.marks.active).map fun m =>
        ((List.range (anon+1)).map fun a =>
          (choose anon a : ℚ) * afterThin price r t f s m a).sum).sum := by
  unfold step expand stepValue
  rw [eq]
  dsimp only
  rw [sum_bind]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext m
  rw [sum_bind]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext a
  unfold afterThin
  dsimp only
  split
  · simp
  rw [sum_bind,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => List.map g _)
  funext mode
  rw [List.map_map]
  exact moves_scale_sum price r t f s _ _ _ _

#print axioms step_nested
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
