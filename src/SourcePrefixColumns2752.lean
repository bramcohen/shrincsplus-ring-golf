import SourceBlockDigit2752

/-! SourceLean2752.md, Pooling before regular column expansion. -/
namespace RetainPacked2752.Pool
open RetainBatch2752
set_option autoImplicit false
set_option maxHeartbeats 1500000

def frontKey (x : Output) := (x.1,x.2.k,x.2.x,x.2.y,x.2.tx,x.2.ty)

def group (u b q : Nat) : Batch Output → Batch Column
  | [] => []
  | x :: xs =>
    if (x::xs).all (fun z => inRange q z.1 && decide (frontKey z.1 = frontKey x.1)) then
      columns q x.1.2 x.1.1 true (pooled u b q (x::xs))
    else expand (regularGood u b q) (x::xs)

theorem swap (xs : Batch Output) (M : Nat → Nat) (N : Output → Nat → Nat)
    (h : ∀ i, M i = value (fun x => N x i) xs) (n : Nat) :
    add M n = value (fun x => add (N x) n) xs := by
  induction n with
  | zero =>
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [value, ← ih, add, add, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    rw [add, ih, h]
    exact add_value _ _ _ _ (fun x => rfl)

theorem fixed (u b q : Nat) (F : Column → Nat) (a : Output) (xs : Batch Output) :
    value F (columns q a.2 a.1 true (pooled u b q xs)) =
    value (fun x => value F (columns q a.2 a.1 true (incoming u b q x.2))) xs := by
  simp only [columns, concat_eq]
  apply swap
  intro n
  simp only [columnsAt]
  split
  · simp only [concat_eq, column_eq]
    apply swap
    intro e
    rw [pooled_eq]
    induction xs with
    | nil => exact Nat.zero_mul _
    | cons x xs ih => rw [value, value, Nat.add_mul, Nat.mul_assoc, ih]
  · induction xs with
    | nil => rfl
    | cons x xs ih => rw [value] at ih; rw [value, value, ← ih, Nat.mul_zero, Nat.zero_add]

theorem align (u b q : Nat) (a x : Output) (h : frontKey x = frontKey a)
    (g : inRange q x = true) :
    columns q a.2 a.1 true (incoming u b q x.2) = regularGood u b q x := by
  simp only [frontKey, Prod.mk.injEq] at h
  obtain ⟨hi,hk,hx,hy,htx,hty⟩ := h
  rw [regularGood, if_pos g]
  unfold regularColumns columns
  refine congrArg (fun f => concat f (q+1)) ?_
  funext n
  simp only [columnsAt, rowKey, hi, hk, hx, hy, htx, hty]

theorem group_eq (u b q : Nat) (F : Column → Nat) (xs : Batch Output) :
    value F (group u b q xs) = value (fun x => value F (regularGood u b q x)) xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [group]
    split
    · rename_i h
      rw [fixed u b q F x.1]
      apply same_value
      intro z hz
      have t := List.all_eq_true.mp h z hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨g,e⟩ := t
      exact congrArg (value F) (align u b q x.1 z.1 e g)
    · exact expand_eq _ _ _

#print axioms swap
#print axioms fixed
#print axioms align
#print axioms group_eq
end RetainPacked2752.Pool
