import RetainBatch2752

namespace RetainBatch2752
set_option autoImplicit false

variable {α : Type}

def partition (index : α → Nat) (bit : Nat) : Batch α → Batch α × Batch α
  | [] => ([],[])
  | x :: xs =>
    let rest := partition index bit xs
    if (index x.1 >>> bit) % 2 = 0 then (x :: rest.1, rest.2)
    else (rest.1, x :: rest.2)

theorem partition_eq (F : α → Nat) (index : α → Nat) (bit : Nat) (xs : Batch α) :
    value F (partition index bit xs).1 + value F (partition index bit xs).2 =
      value F xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [partition, value]
    split <;> simp only [value] <;> omega

def radix [DecidableEq α] (index : α → Nat) : Nat → Batch α → Batch α
  | 0, xs => xs.foldr push []
  | _+1, [] => []
  | n+1, x :: xs =>
    let parts := partition index n (x :: xs)
    radix index n parts.1 ++ radix index n parts.2

theorem radix_eq [DecidableEq α] (F : α → Nat) (index : α → Nat) (bits : Nat)
    (xs : Batch α) : value F (radix index bits xs) = value F xs := by
  induction bits generalizing xs with
  | zero =>
    rw [radix]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, push_eq, ih]; rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [radix, append_eq, ih, ih]
      exact partition_eq F index n _

def sweep [DecidableEq α] (index : α → Nat) (bits unit : Nat) (xs : Batch α) :=
  rounded unit (radix index bits xs)

theorem sweep_le [DecidableEq α] (F : α → Nat) (index : α → Nat) (bits unit : Nat)
    (hu : 0 < unit) (xs : Batch α) :
    value F xs ≤ unit * value F (sweep index bits unit xs) := by
  have h := rounded_le unit hu F (radix index bits xs)
  rw [radix_eq] at h
  exact h

end RetainBatch2752
