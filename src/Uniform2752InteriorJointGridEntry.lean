import Uniform2752InteriorBandCore

/-! JointGridEntry2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
private theorem rowLen (W A n s : Nat) : (gridRow W A n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [gridRow, ih]

private theorem rowEntry (W A n s m : Nat) (hs : s < W) (hm : m < n) :
    (gridRow W A n s).getD m 0 = s * A^m % W := by
  induction m generalizing n s with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [gridRow,List.getD,Nat.mod_eq_of_lt hs]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      change (gridRow W A n (s*A%W)).getD m 0 = _
      rw [ih _ _ (Nat.mod_lt _ (by omega)) (by omega), Nat.mod_mul_mod,
        Nat.mul_assoc, Nat.pow_succ']

theorem gridEntry (n W E A k s c m : Nat)
    (hs : s < W) (hc : c < k) (hm : m < n) :
    (gridAll n W E A k s).getD (c*n + m) 0 = s * E^c * A^m % W := by
  induction c generalizing k s with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      have h : m < (gridRow W A n s).length := by rwa [rowLen]
      simp only [gridAll, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
        List.getD, List.getElem?_append_left h]
      exact rowEntry W A n s m hs hm
  | succ c ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h : (gridRow W A n s).length ≤ (c+1)*n+m := by
        rw [rowLen,Nat.succ_mul]; omega
      have e : (c+1)*n+m-n = c*n+m := by rw [Nat.succ_mul]; omega
      simp only [gridAll, List.getD, List.getElem?_append_right h, rowLen, e]
      change (gridAll n W E A k (s*E%W)).getD (c*n+m) 0 = _
      rw [ih k _ (Nat.mod_lt _ (by omega)) (by omega), Nat.mul_assoc,
        Nat.mod_mul_mod, ← Nat.mul_assoc, Nat.mul_assoc s E, Nat.pow_succ']

theorem vaddEntry (x y : List Nat) (i : Nat) :
    (vadd x y).getD i 0 = x.getD i 0 + y.getD i 0 := by
  induction x generalizing i y with
  | nil => simp [List.getD,vadd]
  | cons a x ih =>
    cases y with
    | nil => simp [List.getD,vadd]
    | cons b y =>
      cases i with
      | zero => rfl
      | succ i => exact ih y i

theorem foldEntry {α : Type} (g : α → List Nat) (l : List α) (z : List Nat) (i : Nat) :
    (l.foldl (fun v a => vadd v (g a)) z).getD i 0 =
      z.getD i 0 + (l.map fun a => (g a).getD i 0).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, vaddEntry, Nat.add_assoc,
      List.map_cons, List.sum_cons]
#print axioms gridEntry
#print axioms vaddEntry
#print axioms foldEntry
end Uniform2752InteriorBandCore.Exact
