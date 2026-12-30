import RetainMaskRows2752
import RetainOverlap2752

namespace RetainPacked2752.Overlap
open FloorLane
set_option autoImplicit false
set_option maxHeartbeats 700000

private theorem extend (f : Nat → Nat → Nat) (m i : Nat) :
    add (fun j => if i+j < m then f i j else 0) m = add (f i) (m-i) := by
  rw [shorten _ 0 (m-i) m (by omega)]
  · unfold segment
    simp only [Nat.sub_zero, Nat.zero_add]
    apply on_range
    intro j hj
    rw [if_pos (by omega)]
  · intro j _ h
    rw [if_neg (by omega)]

theorem exchange (m : Nat) (f : Nat → Nat → Nat) :
    add (fun b => add (f b) (m-b)) m =
      add (fun u => add (fun b => f b u) (m-u)) m := by
  simp only [← extend f m]
  rw [MaskRows.commute]
  apply on_range
  intro u _
  simp only [show ∀ b, b+u = u+b from fun b => Nat.add_comm b u]
  exact extend (fun u b => f b u) m u

def share (q p s u t : Nat) (F : Bool → Panel) (big : Bool) :=
  let e := p-u+s
  add (fun b =>
    if decide (12 < b+u ∨ 12 < e) = big then
      binom (b+t) b * descend (e-s) b * elevate q (b+u) (F big (b+u) (b+t))
    else 0) (min q p + 1-u)

def shared (q p y s : Nat) (F G : Bool → Panel) :=
  add (fun u =>
    let e := p-u+s
    segment (y-e) (min u y + 1) (fun t =>
      pay (share q p s u t F false) (elevate q e (G false e (y-t))) +
      pay (share q p s u t F true) (elevate q e (G true e (y-t))))) (min q p + 1)

private theorem pay_eq (x y : Nat) : pay x y = x*y := by
  unfold pay
  split
  · subst x; simp
  · rfl

private theorem distribute (f : Nat → Nat) (m x : Nat) :
    add f m * x = add (fun i => f i * x) m := by
  induction m with
  | zero => simp [add]
  | succ m ih => rw [add, Nat.add_mul, ih, add]

private theorem inner (q p y s u t : Nat) (F G : Bool → Panel) :
    let e := p-u+s
    pay (share q p s u t F false) (elevate q e (G false e (y-t))) +
      pay (share q p s u t F true) (elevate q e (G true e (y-t))) =
    add (fun b => ticket q p y s F G b (b+u) (b+t)) (min q p + 1-u) := by
  simp only [share, pay_eq, distribute, ← sumPair]
  apply on_range
  intro b hb
  have h : p-(b+u)+s+b = p-u+s := by omega
  simp only [ticket, h, Nat.add_sub_cancel_left, pay_eq]
  cases he : decide (12 < b+u ∨ 12 < p-u+s) <;> simp [Nat.mul_assoc]

theorem shared_eq (q p y s : Nat) (F G : Bool → Panel) :
    shared q p y s F G = clipped q p y s F G := by
  unfold shared clipped
  simp only [segment]
  rw [exchange (min q p + 1) (fun b u => add (fun j =>
    ticket q p y s F G b (b+u) (b+(y-(p-(b+u)+s+b))+j))
      (min (b+u) (y+b)+1-(b+(y-(p-(b+u)+s+b)))))]
  apply on_range
  intro u _
  simp only [inner]
  rw [MaskRows.commute]
  apply on_range
  intro b hb
  have h : p-(b+u)+s+b = p-u+s := by omega
  rw [h, show min (b+u) (y+b)+1-(b+(y-(p-u+s))) = min u y + 1-(y-(p-u+s)) by omega]
  simp only [Nat.add_assoc]

end RetainPacked2752.Overlap
