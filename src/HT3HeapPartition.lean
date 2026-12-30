import Std

/-! SignLogHT3HeapReturn2752, projection and flattening. Parent
division partitions the frame interval without evaluating the trees. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

inductive Below (j : Nat) : Nat → Prop where
  | root : Below j j
  | child {k : Nat} : j < k → Below j (k / 2) → Below j k

variable {j k : Nat}

theorem Below.lower (h : Below j k) : j ≤ k := by
  cases h with
  | root => exact Nat.le_refl _
  | child lt _ => omega

theorem Below.strict (h : Below j k) (ne : k ≠ j) : 2*j ≤ k := by
  cases h with
  | root => contradiction
  | child _ p => have := p.lower; omega

theorem Below.up (h : Below j k) (ne : k ≠ j) : Below j (k/2) := by
  cases h with
  | root => contradiction
  | child _ p => exact p

theorem Below.split (h : Below j k) :
    k = j ∨ Below (2*j) k ∨ Below (2*j+1) k := by
  induction h with
  | root => exact Or.inl rfl
  | @child k lt p ih =>
    right
    rcases ih with eq | l | r
    · rcases show k = 2*j ∨ k = 2*j+1 by omega with h | h
      · exact Or.inl (h.symm ▸ Below.root)
      · exact Or.inr (h.symm ▸ Below.root)
    · exact Or.inl (.child (by have := l.lower; omega) l)
    · exact Or.inr (.child (by have := r.lower; omega) r)

theorem Below.siblings (pos : 0 < j) (l : Below (2*j) k) (r : Below (2*j+1) k) :
    False := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have lo := r.lower
    have strict := l.strict (by omega)
    exact ih (k/2) (by omega) (l.up (by omega)) (r.up (by omega))

theorem Below.tip (h : Below j k) (last : 412 ≤ j) (hi : k < 824) : k = j := by
  by_cases eq : k = j
  · exact eq
  · have := h.strict eq
    omega

theorem roots (lo : 2 ≤ k) : Below 2 k ∨ Below 3 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k = 2
    · exact Or.inl (e.symm ▸ Below.root)
    by_cases e' : k = 3
    · exact Or.inr (e'.symm ▸ Below.root)
    rcases ih (k/2) (by omega) (by omega) with l | r
    · exact Or.inl (.child (by omega) l)
    · exact Or.inr (.child (by omega) r)

theorem Below.parent {a : Nat} (pos : 0 < j) (h : Below a k)
    (side : a = 2*j ∨ a = 2*j+1) : Below j k := by
  induction h with
  | root =>
    apply Below.child (by omega)
    rw [show a / 2 = j by omega]
    exact Below.root
  | child lt _ ih => exact .child (by omega) ih

theorem fuel {f : Nat} (h : 412 ≤ j * 2^(f+1)) :
    412 ≤ (2*j) * 2^f ∧ 412 ≤ (2*j+1) * 2^f := by
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2,← Nat.mul_assoc] at h
  exact ⟨h,Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end Alias29.U2752.Top.HeapReturn
