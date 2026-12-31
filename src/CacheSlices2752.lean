import Alias29Cache
namespace Alias29.FastRows.Slices

abbrev Row := Nat × Nat

def key (i : Nat) : Query :=
  ⟨decide (94325 ≤ i), i/8575%11, i/1715%5, i/343%5, i/49%7, i/7%7, i%7⟩

def good (x : Row) : Bool := decide ((key x.1).compute = (x.2 : Int))

private def leaf : List Row → Cache
  | [] => .entry (key 0) (key 0).compute
  | x :: _ => .entry (key x.1) (x.2 : Int)

private theorem leaf_valid (xs : List Row) (h : xs.all good = true) : (leaf xs).valid := by
  cases xs with
  | nil => exact Eq.refl _
  | cons x xs =>
    change (key x.1).compute = (x.2 : Int)
    rw [List.all_cons, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
#print axioms leaf_valid

def build : Nat → List Row → Cache
  | 0, xs => leaf xs
  | n+1, xs =>
    if xs.length < 2 then leaf xs else
    let m := xs.length / 2
    .fork (xs.getD m (0,0)).1 (build n (xs.take m)) (build n (xs.drop m))

theorem build_valid (n : Nat) (xs : List Row) (h : xs.all good = true) :
    (build n xs).valid := by
  induction n generalizing xs with
  | zero => exact leaf_valid xs h
  | succ n ih =>
    rw [build]
    split
    · exact leaf_valid xs h
    · let m := xs.length / 2
      have both : (xs.take m).all good = true ∧ (xs.drop m).all good = true := by
        rw [← Bool.and_eq_true, ← List.all_append, List.take_append_drop]
        exact h
      exact And.intro (ih _ both.1) (ih _ both.2)
#print axioms build_valid

theorem three (xs : List Row)
    (a : (xs.take 8).all good = true)
    (b : ((xs.drop 8).take 8).all good = true)
    (c : (xs.drop 16).all good = true) : xs.all good = true := by
  have d : (xs.drop 8).all good = true := by
    rw [← List.take_append_drop 8 (xs.drop 8), List.all_append, b, List.drop_drop]
    exact c
  rw [← List.take_append_drop 8 xs, List.all_append, a, d]
  rfl
#print axioms three

end Alias29.FastRows.Slices
