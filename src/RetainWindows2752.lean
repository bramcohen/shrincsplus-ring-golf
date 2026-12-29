import RetainBatch2752

namespace RetainBatch2752
set_option autoImplicit false

variable {α : Type}

/-- A subtotal uses the original list order and retains its exact integer scale. -/
def window (f : α → Nat) (xs : Batch α) (first count : Nat) :=
  value f ((xs.drop first).take count)

theorem window_step {f : α → Nat} {xs : Batch α} {first count a b : Nat}
    (head : window f xs first count = a)
    (tail : value f (xs.drop (first+count)) = b) :
    value f (xs.drop first) = a+b := by
  rw [← head, ← tail, window, ← List.drop_drop, ← append_eq, List.take_append_drop]

theorem window_last {f : α → Nat} {xs : Batch α} {first count a : Nat}
    (head : window f xs first count = a) (done : xs.length ≤ first+count) :
    value f (xs.drop first) = a := by
  have h : value f (xs.drop (first+count)) = 0 := by
    rw [List.drop_eq_nil_of_le done]
    rfl
  exact window_step head h

theorem window_start {f : α → Nat} {xs : Batch α} {a : Nat}
    (total : value f (xs.drop 0) = a) : value f xs = a := by
  simpa using total

end RetainBatch2752
