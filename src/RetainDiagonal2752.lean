import RetainFinalRows2752

namespace RetainPacked2752.FloorLane
set_option autoImplicit false

private theorem step (f : Nat → Nat) (n : Nat) : add f (n+1) = add f n + f n := rfl

theorem sumPair (f g : Nat → Nat) (n : Nat) :
    add (fun i => f i + g i) n = add f n + add g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, ih, step f, step g]; omega

theorem reindexRows (F : Nat → Nat → Nat) (n : Nat) :
    add (fun l => add (F l) (n-l)) n =
      add (fun r => add (fun l => F l (r-l)) (r+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have splitRow :
        add (fun l => add (F l) (n+1-l)) (n+1) =
        add (fun l => add (F l) (n-l) + F l (n-l)) (n+1) := by
      suffices h : ∀ m, m ≤ n+1 →
          add (fun l => add (F l) (n+1-l)) m =
          add (fun l => add (F l) (n-l) + F l (n-l)) m from h _ (Nat.le_refl _)
      intro m
      induction m with
      | zero => intro; rfl
      | succ m hm =>
        intro le
        rw [add, hm (by omega), step (fun l => add (F l) (n-l) + F l (n-l)),
          show n+1-m = n-m+1 by omega, step (F m)]
    rw [splitRow, sumPair, step (fun l => add (F l) (n-l)), ih, Nat.sub_self, show add (F n) 0 = 0 by rfl,
      Nat.add_zero, step (fun r => add (fun l => F l (r-l)) (r+1))]

end RetainPacked2752.FloorLane
