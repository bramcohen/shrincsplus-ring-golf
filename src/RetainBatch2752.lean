import Std

namespace RetainBatch2752
set_option autoImplicit false

abbrev Batch (α : Type) := List (α × Nat)
variable {α β : Type}

def value (F : α → Nat) : Batch α → Nat
  | [] => 0
  | (a,n) :: rest => n * F a + value F rest

theorem perm (F : α → Nat) {xs ys : Batch α} (h : xs.Perm ys) :
    value F xs = value F ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [value, ih]
  | swap x y _ => simp only [value, Nat.add_left_comm]
  | trans _ _ ih ij => exact ih.trans ij

def push [DecidableEq α] (x : α × Nat) : Batch α → Batch α
  | [] => [x]
  | y :: ys =>
    if x.1 = y.1 then (x.1,x.2+y.2) :: ys else x :: y :: ys

theorem push_eq [DecidableEq α] (F : α → Nat) (x : α × Nat) (xs : Batch α) :
    value F (push x xs) = x.2 * F x.1 + value F xs := by
  rcases x with ⟨a,n⟩
  rcases xs with _ | ⟨⟨b,m⟩,ys⟩
  · rfl
  by_cases h : a = b
  · subst b
    simp [push, value, Nat.add_mul, Nat.add_assoc]
  · simp [push, value, h]

def collect [DecidableEq α] (index : α → Nat) (xs : Batch α) :=
  (xs.mergeSort (fun x y => decide (index x.1 ≤ index y.1))).foldr push []

theorem collect_eq [DecidableEq α] (F : α → Nat) (index : α → Nat) (xs : Batch α) :
    value F (collect index xs) = value F xs := by
  have fold (ys : Batch α) : value F (ys.foldr push []) = value F ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.foldr_cons, push_eq, ih]; rfl
  unfold collect
  rw [fold]
  exact perm F (List.mergeSort_perm ..)

def up (unit n : Nat) := (n + unit - 1) / unit

theorem up_le (unit n : Nat) (hu : 0 < unit) : n ≤ unit * up unit n := by
  have h := Nat.div_add_mod (n + unit - 1) unit
  have h' := Nat.mod_lt (n + unit - 1) hu
  unfold up
  omega

def rounded (unit : Nat) (xs : Batch α) : Batch α :=
  xs.map fun x => (x.1, up unit x.2)

theorem rounded_le (unit : Nat) (hu : 0 < unit) (F : α → Nat) (xs : Batch α) :
    value F xs ≤ unit * value F (rounded unit xs) := by
  induction xs with
  | nil => simp [value, rounded]
  | cons x xs ih =>
    change x.2 * F x.1 + value F xs ≤
      unit * (up unit x.2 * F x.1 + value F (rounded unit xs))
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (up_le _ _ hu)) ih


theorem append_eq (F : α → Nat) (xs ys : Batch α) :
    value F (xs ++ ys) = value F xs + value F ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append, value, ih, Nat.add_assoc]

def scale (n : Nat) (xs : Batch α) : Batch α :=
  xs.map fun x => (x.1, n * x.2)

theorem scale_eq (F : α → Nat) (n : Nat) (xs : Batch α) :
    value F (scale n xs) = n * value F xs := by
  induction xs with
  | nil => simp [scale, value]
  | cons x xs ih =>
    change n * x.2 * F x.1 + value F (scale n xs) = n * (x.2 * F x.1 + value F xs)
    rw [ih, Nat.mul_add, Nat.mul_assoc]

def expand (f : α → Batch β) (xs : Batch α) : Batch β :=
  xs.flatMap fun x => scale x.2 (f x.1)

theorem expand_eq (F : β → Nat) (f : α → Batch β) (xs : Batch α) :
    value F (expand f xs) = value (fun a => value F (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change value F (scale x.2 (f x.1) ++ expand f xs) = _
    rw [append_eq, scale_eq, ih]
    rfl

def advance [DecidableEq β] (index : β → Nat) (unit : Nat)
    (f : α → Batch β) (xs : Batch α) (fresh : Batch β) :=
  rounded unit (collect index (expand f xs ++ fresh))

theorem advance_le [DecidableEq β] (index : β → Nat) (unit : Nat) (hu : 0 < unit)
    (f : α → Batch β) (xs : Batch α) (fresh : Batch β) (F : β → Nat) :
    value (fun a => value F (f a)) xs + value F fresh ≤
      unit * value F (advance index unit f xs fresh) := by
  unfold advance
  apply Nat.le_trans _ (rounded_le unit hu F _)
  rw [collect_eq, append_eq, expand_eq]
  exact Nat.le_refl _

end RetainBatch2752

#print axioms RetainBatch2752.advance_le
