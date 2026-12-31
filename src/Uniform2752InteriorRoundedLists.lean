import Uniform2752InteriorBandTargets
import Mathlib.Tactic

/-! Ordered comparison of the exact and rounded evaluators. See JointRecur2752. -/
namespace Uniform2752InteriorBandTargets.Rounding
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {A B C D : Type} {R : A → B → Prop} {P : C → D → Prop}
  {xs : List A} {ys : List B}

inductive Aligned (r : A → B → Prop) : List A → List B → Prop
  | nil : Aligned r [] []
  | cons {x y l m} : r x y → Aligned r l m → Aligned r (x :: l) (y :: m)

theorem same (l : List A) : Aligned Eq l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem Aligned.join (h : Aligned R xs ys) {u v} (t : Aligned R u v) :
    Aligned R (xs ++ u) (ys ++ v) := by
  induction h with
  | nil => exact t
  | cons e _ ih => exact .cons e ih

theorem Aligned.maps (h : Aligned R xs ys) {f : A → C} {g : B → D}
    (step : ∀ x y, R x y → P (f x) (g y)) :
    Aligned P (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (step _ _ e) ih

theorem Aligned.folds (h : Aligned R xs ys) {f : C → A → C} {g : D → B → D}
    {u : C} {v : D} (start : P u v)
    (step : ∀ a b x y, P a b → R x y → P (f a x) (g b y)) :
    P (xs.foldl f u) (ys.foldl g v) := by
  induction h generalizing u v with
  | nil => exact start
  | cons e _ ih => exact ih (step _ _ _ _ start e)

theorem Aligned.read (h : Aligned R xs ys) (n : Nat) {x : A} {y : B} (e : R x y) :
    R (xs.getD n x) (ys.getD n y) := by
  induction h generalizing n with
  | nil => simpa [List.getD] using e
  | cons a _ ih =>
    cases n with
    | zero => exact a
    | succ i => exact ih i

def Key (r : A → B → Prop) (x : Nat × A) (y : Nat × B) := x.1 = y.1 ∧ r x.2 y.2

theorem Aligned.zipped (h : Aligned R xs ys) (l : List Nat) :
    Aligned (Key R) (l.zip xs) (l.zip ys) := by
  induction h generalizing l with
  | nil => cases l <;> exact .nil
  | cons e _ ih =>
    cases l with
    | nil => exact .nil
    | cons _ l => exact .cons ⟨rfl,e⟩ (ih l)

def seek {E : Type} (k : Nat) (l : List (Nat × E)) := l.find? (fun p => p.1 == k)

theorem search {l : List (Nat × A)} {m : List (Nat × B)}
    (h : Aligned (Key R) l m) (k : Nat) :
    (seek k l = none ∧ seek k m = none) ∨
      ∃ a b, seek k l = some a ∧ seek k m = some b ∧ Key R a b := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons x y l m e _ ih =>
    by_cases hit : y.1 = k
    · exact .inr ⟨x,y,by simp [seek,List.find?_cons,e.1,hit],
        by simp [seek,List.find?_cons,hit],e⟩
    · simpa [seek,List.find?_cons,e.1,hit] using ih

def Lane (x : ℚ × ℚ) (y : Nat × Nat) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
abbrev V := Aligned Lane
abbrev F := Aligned (Key V)
abbrev Z := Aligned (Key F)

theorem zero : Lane (0,0) (0,0) := by simp [Lane]

theorem lookupLe {l m} (h : F l m) (k : Nat) {a b} (fallback : V a b) :
    V ((qlookup l k).getD a) ((lookup m k).getD b) := by
  unfold qlookup lookup
  rcases search h k with ⟨e,d⟩ | ⟨x,y,e,d,t⟩
  · unfold seek at e d
    rw [e,d]
    exact fallback
  · unfold seek at e d
    rw [e,d]
    exact t.2

theorem changeLe {l m} (h : Z l m) (d f : Nat) {a b} (v : V a b) :
    Z (qaddChange l d f a) (addChange m d f b) := by
  unfold qaddChange addChange
  rcases search h d with ⟨e,t⟩ | ⟨x,y,e,t,_⟩
  · unfold seek at e t
    rw [e,t]
    exact h.join (.cons ⟨rfl,.cons ⟨rfl,v⟩ .nil⟩ .nil)
  · unfold seek at e t
    rw [e,t]
    refine h.maps ?_
    intro i j ij
    rw [ij.1]
    split
    · exact ⟨rfl,ij.2.join (.cons ⟨rfl,v⟩ .nil)⟩
    · exact ij

#print axioms same
#print axioms Aligned.join
#print axioms Aligned.maps
#print axioms Aligned.folds
#print axioms Aligned.read
#print axioms Aligned.zipped
#print axioms search
#print axioms zero
#print axioms lookupLe
#print axioms changeLe

end Uniform2752InteriorBandTargets.Rounding
