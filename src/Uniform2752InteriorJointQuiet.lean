import Uniform2752InteriorJointCleared

/-! JointQuiet2752. -/
namespace Uniform2752InteriorBandMatrix.Exact
set_option autoImplicit false
def quiet : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _::ys => 0::ys
  | q+1, y::ys => y::quiet q ys

theorem dotQuiet (xs ys : List Nat) (q : Nat) :
    dot xs ys = xs.getD q 0 * ys.getD q 0 + dot xs (quiet q ys) := by
  induction ys generalizing q xs with
  | nil => cases xs <;> simp [dot,quiet,List.getD]
  | cons y ys ih =>
    cases xs with
    | nil => simp [dot,List.getD]
    | cons x xs =>
      cases q with
      | zero => simp [dot,List.getD,quiet]
      | succ q =>
        change x*y + dot xs ys = xs.getD q 0 * ys.getD q 0 + (x*y + dot xs (quiet q ys))
        rw [ih,Nat.add_left_comm]

theorem dotMono (x y z : List Nat) (le : ∀ i, x.getD i 0 ≤ y.getD i 0) :
    dot x z ≤ dot y z := by
  induction z generalizing x y with
  | nil => cases x <;> cases y <;> simp [dot]
  | cons a z ih =>
    have h₀ : x.getD 0 0 ≤ y.getD 0 0 := le 0
    have peel (l : List Nat) : dot l (a::z) = l.getD 0 0 * a + dot l.tail z := by
      cases l <;> simp [dot,List.getD]
    rw [peel,peel y]
    apply Nat.add_le_add (Nat.mul_le_mul_right a h₀)
    apply ih
    intro i
    simpa [List.getD] using le (i+1)

theorem splitQuiet (M : MatIn) (cost row : List Nat)
    (hf : M.free ∈ [0,1,2,4,8]) (hc : cost.length = 16)
    (hd : required M &&& M.free = 0) (hl : M.last = false) :
    splitWith M cost row = (row.getD (required M) 0 * cost.getD (required M) 0,
      dot row (quiet (required M) (effective M.free cost))) := by
  have h := dotQuiet row (effective M.free cost) (required M)
  rw [clearAt _ _ _ hf hc (requiredLt M),off,hd,Nat.sub_zero] at h
  simp only [splitWith,hl,Bool.false_eq_true,if_false]
  unfold effective at h ⊢
  rw [h,Nat.add_sub_cancel_left]

theorem splitMono (M : MatIn) (cost x y : List Nat)
    (hf : M.free ∈ [0,1,2,4,8]) (hc : cost.length = 16)
    (hd : required M &&& M.free = 0)
    (le : ∀ i, x.getD i 0 ≤ y.getD i 0) :
    (splitWith M cost x).1 ≤ (splitWith M cost y).1 ∧
    (splitWith M cost x).2 ≤ (splitWith M cost y).2 := by
  cases hl : M.last with
  | true =>
    simp only [splitWith,hl,if_true]
    exact ⟨dotMono x y _ le,Nat.le_refl _⟩
  | false =>
    rw [splitQuiet M cost x hf hc hd hl,
      splitQuiet M cost y hf hc hd hl]
    exact ⟨Nat.mul_le_mul_right _ (le _),dotMono x y _ le⟩
#print axioms dotQuiet
#print axioms dotMono
#print axioms splitQuiet
#print axioms splitMono
end Uniform2752InteriorBandMatrix.Exact
