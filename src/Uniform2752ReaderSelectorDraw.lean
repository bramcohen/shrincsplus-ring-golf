import Uniform2752ReaderPositiveDraw

/-! ReaderTagLaw2752 §3. Independent finite selector entries, with
a specified value on an empty option fibre. Equal selector outcomes
are merged by Draw.push. -/
namespace Uniform2752.Reader.Prep.Draw
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def uniform (A : Type) [Fintype A] [Nonempty A] : Draw where
  I := A
  wt _ := 1 / (Fintype.card A : ℚ)
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card A : ℚ) ≠ 0 := by positivity
    field_simp

def options {A : Type} (s : Finset A) (fallback : A) :=
  if s.Nonempty then s else {fallback}

def optionDraw {A : Type} (s : Finset A) (fallback : A) : Draw :=
  have h : (options s fallback).Nonempty := by
    unfold options
    split
    · assumption
    · exact singleton_nonempty _
  have : Nonempty (↥(options s fallback)) := h.to_subtype
  uniform (↥(options s fallback))

variable {J : Type} [Fintype J] [DecidableEq J] (entry : J → Draw)

def independent : Draw where
  I := ∀ j, (entry j).I
  wt x := ∏ j, (entry j).wt (x j)
  pos x := prod_pos fun j _ => (entry j).pos _
  total := by
    rw [← Fintype.prod_sum (fun j i => (entry j).wt i)]
    simp only [Draw.total,prod_const_one]

def selector {B : Type} [DecidableEq B] (f : (∀ j, (entry j).I) → B) : Draw :=
  (independent entry).push f

end
end Uniform2752.Reader.Prep.Draw
