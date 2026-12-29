import RetainCondense2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

theorem Encodes.splitAt {u b q : Nat} (xs : Batch Output) (n : Nat)
    {ys ws : Batch Column}
    (a : Encodes u b q (xs.take n) ys) (c : Encodes u b q (xs.drop n) ws) :
    Encodes u b q xs (ys ++ ws) := by
  have h := a.append c
  rw [List.take_append_drop] at h
  exact h

end RetainPacked2752
