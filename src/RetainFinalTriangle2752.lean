import RetainFloorLane2752

namespace RetainPacked2752.FloorLane
set_option autoImplicit false

theorem append_range (f : Nat → Nat) (a b : Nat) :
    add f (a+b) = add f a + add (fun i => f (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, add, ih, Nat.add_assoc]; rfl

theorem blocks (f : Nat → Nat) (w b : Nat) :
    add f (w*b) = add (fun l => add (fun e => f (w*l+e)) w) b := by
  induction b with
  | zero => simp [add]
  | succ b ih => rw [Nat.mul_succ, append_range, ih]; rfl

theorem truncate (f : Nat → Nat) (a b : Nat) (le : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f j = 0) : add f b = add f a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases hb : a = b+1
    · rw [hb]
    rw [add, h b (by omega) (by omega), Nat.add_zero, ih (by omega) (fun j ha hj => h j ha (by omega))]

def triangle (q K : Nat) (f : Nat → Nat) :=
  if K ≤ q then
    add (fun l => add (fun e => f ((q+1)*l+e)) (q-K-l+1)) (q-K+1)
  else 0

theorem triangle_eq (q K : Nat) (f : Nat → Nat)
    (zero : ∀ l e, e ≤ q → q < K+e+l → f ((q+1)*l+e) = 0) :
    triangle q K f = add f ((q+1)^2) := by
  rw [Nat.pow_two, blocks, triangle]
  split
  next h =>
    let g := fun l => add (fun e => f ((q+1)*l+e)) (q+1)
    have cut_g : add g (q+1) = add g (q-K+1) := by
      apply truncate _ _ _ (by omega)
      intro l hl _
      apply Low.sum_zero
      intro e he
      exact zero l e (by omega) (by omega)
    rw [cut_g]
    suffices he : (fun l => add (fun e => f ((q+1)*l+e)) (q-K-l+1)) = g by rw [he]
    funext l
    symm
    apply truncate _ _ _ (by omega)
    intro e hb he
    exact zero l e (by omega) (by omega)
  next h =>
    symm
    apply Low.sum_zero
    intro l _
    apply Low.sum_zero
    intro e he
    exact zero l e (by omega) (by omega)

end RetainPacked2752.FloorLane
