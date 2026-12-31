import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.IntervalCases
section
namespace ShrincsGolfCandidate.CodeW
def roundL (r : Nat) : Nat := if r < 2 then 4 else if r < 14 then 3 else 2
def caps (r : Nat) : List Nat :=
 if r = 0 then [5, 6, 8, 8] else if r = 1 then [6, 7, 7, 4] else if r < 14 then [8, 8, 6] else [9, 12, 19]
def cap (r d : Nat) : Nat := (caps r).getD d 0
def roundE (r : Nat) : Nat := if r = 0 then 8 else if r < 2 then 9 else if r < 14 then 9 else 19
def roundN (_ : Nat) : Nat := 255
def cwList : List Nat → Nat → List (List Nat)
 | [], E => if E = 0 then [[]] else []
 | c :: cs, E => (List.range (min c E + 1)).flatMap fun d => (cwList cs (E - d)).map (d :: ·)
def wt0 : List Nat := [12,5,3,2,2,2,3,5,8,5,3,2,2,2,2,3,4,3,2,2,1,1,2,3,2,2,1,1,1,2,2,2,1,2,2,2,2,1,3,3,3,3,5,2,2,1,1,2,2,5,3,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,3,1,1,1,1,2,2,2,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,2]
def wt1 : List Nat := [1,2,3,1,1,2,3,1,1,1,2,3,1,1,1,1,2,2,1,1,2,2,2,2,1,2,2,2,2,2,2,3,3,3,2,2,2,3,2,1,2,2,3,1,1,1,1,2,2,1,1,1,2,2,1,1,1,2,2,1,1,2,2,2,2,2,2,2,2,2,2,3,2,1,1,1,2,2,1,1,1,2,2,1,1,1,1,2,1,1,1,2,1,1,2,2,2,2,1,1,2,2,2,1,1,1,2,2,1,1,1,1,2,1,1,1,1,1,1,2,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,1,1,1,2,1,1,1,1,1,2,2,2,2,2,1,1,2,1,1]
def wtM : List Nat := [4,4,4,5,6,8,7,5,5,5,6,7,9,7,6,5,5,5,5,7,7,6,5,4,4,5,5,6,5,4,4,4,5,5,5,5,4,5,5,5,5,5,6,6,6,7,7]
def wt14 : List Nat := [5,4,4,3,3,2,2,2,2,1,1,1,0,4,4,4,3,3,3,2,2,2,2,1,1,1,4,3,3,3,3,3,2,2,2,2,2,2,1,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,0,1,1,2,2,2,2,2,2,2,2,3,3,0,0,1,1,1,2,2,2,2,3,3,3,2,0,0,0,1,1,1,2,2,2,3,3,3,0,0,0,0,1,1,2,2,3,3,3]
def roundWt (r : Nat) : List Nat :=
 if r = 0 then wt0 else if r = 1 then wt1 else if r < 14 then wtM else wt14
def words (r : Nat) : List (List Nat) :=
 ((cwList (caps r) (roundE r)).zip (roundWt r)).flatMap fun p => List.replicate p.2 p.1
def digitsOf (r k : Nat) : List Nat := (words r).getD k []
theorem words_length : ∀ r < 15, (words r).length = roundN r := by decide +kernel
theorem words_spec : ∀ r < 15, ∀ w ∈ words r, w.length = (caps r).length ∧ w.sum = roundE r ∧
 ∀ d < w.length, w.getD d 0 ≤ cap r d := by decide +kernel
instance (r : Nat) : NeZero (roundN r) := ⟨by unfold roundN; decide⟩
structure Choice where
 u : Fin 64
 lf : (r : Fin 15) → Fin (2 ^ roundL r)
 wd : (r : Fin 15) → Fin (roundN r)
 deriving DecidableEq
def choiceEquiv : Choice ≃ Fin 64 × ((r : Fin 15) → Fin (2 ^ roundL r)) × ((r : Fin 15) → Fin (roundN r)) where
 toFun c := (c.u, c.lf, c.wd)
 invFun t := ⟨t.1, t.2.1, t.2.2⟩
 left_inv _ := rfl
 right_inv _ := rfl
instance : Fintype Choice := Fintype.ofEquiv _ choiceEquiv.symm
instance : Inhabited Choice := ⟨⟨0, fun _ => 0, fun _ => 0⟩⟩
def Choice.leaf (c : Choice) (r : Nat) : Nat := if h : r < 15 then (c.lf ⟨r, h⟩).val else 0
def Choice.digits (c : Choice) (r : Nat) : List Nat := if h : r < 15 then digitsOf r (c.wd ⟨r, h⟩).val else []
def Choice.digit (c : Choice) (r d : Nat) : Nat := (c.digits r).getD d 0
end ShrincsGolfCandidate.CodeW
end
section
namespace ShrincsGolfCandidate.CodeW
open scoped BigOperators
noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
 (∑ a : A, f a) / (Fintype.card A : ℚ)
theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
  umean A (fun _ => c) = c := by
 unfold umean
 have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
 simp [Finset.sum_const, nsmul_eq_mul, hc]
theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
  umean A f ≤ umean A g := by
 unfold umean
 exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)
theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
  0 ≤ umean A f := by
 unfold umean
 exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)
theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
  umean A f = umean A g := by
 unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a
theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
  umean A (fun a => f a + g a) = umean A f + umean A g := by
 unfold umean; rw [Finset.sum_add_distrib, add_div]
theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
  umean A (fun a => c * f a) = c * umean A f := by
 unfold umean; rw [← Finset.mul_sum, mul_div_assoc]
theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
  umean A (fun a => f a * c) = umean A f * c := by
 unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]
theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
  umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
 unfold umean; rw [Finset.sum_comm, Finset.sum_div]
theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
  umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
 unfold umean
 simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
 rw [Fintype.sum_prod_type]
theorem umean_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
  umean (A × B) (fun p => f p.1 * g p.2) = umean A f * umean B g := by
 rw [umean_prod]
 simp_rw [umean_mul_left, umean_mul_right]
theorem umean_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
  umean (A × B) (fun p => f p.1) = umean A f := by
 rw [umean_prod]
 exact umean_congr fun a => umean_const B (f a)
theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
  umean A (fun a => f (e a)) = umean B f := by
 unfold umean
 rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]
end ShrincsGolfCandidate.CodeW
end
section
namespace ShrincsGolfCandidate.CodeW
def agr (L j a b : Nat) : Prop := a / 2 ^ (L - j) = b / 2 ^ (L - j)
instance (L j a b : Nat) : Decidable (agr L j a b) := inferInstanceAs (Decidable (_ = _))
def meets (r d : Nat) (t h : Choice) : Prop :=
 agr (roundL r) d (t.leaf r) (h.leaf r) ∧ (¬ agr (roundL r) (d + 1) (t.leaf r) (h.leaf r) ∨ t.digit r d ≤ h.digit r d)
def leafSent (t h : Choice) : Prop := t.digit 14 2 = 0 ∧ agr 2 1 (t.leaf 14) (h.leaf 14) ∧ h.digit 14 1 = cap 14 1
abbrev Pth (U : Nat) : Type := Fin U × ((r : Fin 14) → Fin (2 ^ roundL r))
section
attribute [local instance 10] Classical.propDecidable
end
end ShrincsGolfCandidate.CodeW
end
section
namespace ShrincsGolfCandidate.CodeW.Mean
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {T : Type}
end
end ShrincsGolfCandidate.CodeW.Mean
end
section
namespace ShrincsGolfCandidate.CodeW.Mean
open Finset
variable {I : Type}
abbrev Rd (I : Type) (r : ℕ) : Type := (Fin (2 ^ roundL r) × Fin (roundN r)) × (I → Fin (2 ^ roundL r) × Fin (roundN r))
instance (I : Type) (r : ℕ) : Nonempty (Rd I r) := ⟨⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
section
attribute [local instance 10] Classical.propDecidable
end
end ShrincsGolfCandidate.CodeW.Mean
end
