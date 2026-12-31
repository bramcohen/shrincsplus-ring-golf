import Uniform2752InteriorBandAdvSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {n : ℕ}

def atom (i : Fin n) (a : ℕ) (j : Fin n) := if j = i then a else 0

def linearEntry (l r : ℕ → Bool → Fin n) (m : Bool) (e : Entry) (j : Fin n) :=
  atom (l e.h m) e.a j + atom (r e.h m) (e.b + e.t) j +
  (atom (l e.h false) e.x j + atom (r e.h false) (e.y + e.z) j)

def linearRow (l r : ℕ → Bool → Fin n) (m : Bool) (es : List Entry) (j : Fin n) :=
  (es.map fun e => linearEntry l r m e j).sum

theorem atom_dot (i : Fin n) (a : ℕ) (X : Fin n → ℚ) :
    (∑ j, (atom i a j : ℚ) * X j) = (a : ℚ) * X i := by
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [atom]
  intro j _ h
  simp [atom,h]

theorem linear_three (a b t : ℕ) {u v U V : ℚ} (left : u ≤ U) (right : max u v ≤ V) :
    (a : ℚ)*u + b*v + t*max u v ≤ (a : ℚ)*U + ((b+t : ℕ) : ℚ)*V := by
  rw [Nat.cast_add, add_mul, ← add_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left left (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans right) (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left right (Nat.cast_nonneg _))

theorem linear_entry_upper (l r : ℕ → Bool → Fin n) (m : Bool)
    (L R : QVec) (e : Entry) (X : Fin n → ℚ)
    (bound : ∀ b : Bool, component b (qat L e.h) ≤ X (l e.h b) ∧
      max (component b (qat L e.h)) (component b (qat R e.h)) ≤ X (r e.h b)) :
    component m (contribution L R e) ≤ ∑ j, (linearEntry l r m e j : ℚ) * X j := by
  simp only [linearEntry, Nat.cast_add, add_mul, sum_add_distrib, atom_dot]
  have h := add_le_add (linear_three e.a e.b e.t (bound m).1 (bound m).2)
    (linear_three e.x e.y e.z (bound false).1 (bound false).2)
  cases m <;> simpa [component, contribution, Nat.cast_add, add_mul] using h

theorem linear_upper (l r : ℕ → Bool → Fin n) (m : Bool)
    (L R : QVec) (es : List Entry) (X : Fin n → ℚ)
    (bound : ∀ e ∈ es, ∀ b : Bool,
      component b (qat L e.h) ≤ X (l e.h b) ∧
      max (component b (qat L e.h)) (component b (qat R e.h)) ≤ X (r e.h b)) :
    component m (qadvRow L R es) ≤ ∑ j, (linearRow l r m es j : ℚ) * X j := by
  induction es with
  | nil => simp [linearRow, qadvRow, component]
  | cons e es ih =>
    have cons (j : Fin n) : linearRow l r m (e::es) j =
        linearEntry l r m e j + linearRow l r m es j := by simp [linearRow]
    rw [adv_cons]
    simp only [cons, Nat.cast_add, add_mul, sum_add_distrib]
    have h := add_le_add (linear_entry_upper l r m L R e X (bound e (by simp)))
      (ih (fun f hf => bound f (by simp [hf])))
    cases m <;> simpa [component,addPair] using h

#print axioms atom_dot
#print axioms linear_three
#print axioms linear_entry_upper
#print axioms linear_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
