import Mathlib

/-! Ordered small markers. An injection names the list positions
used by outgoing edges. The sum allows repetitions only after the
falling price and the selected positions have been fixed. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} [Fintype X] {k l : ℕ}

def atPlace (w : X → ℚ) (edge : Fin l → X → ℚ) (e : Fin l ↪ Fin k) (j : Fin k) (x : X) :=
  if h : ∃ i, e i = j then w x * edge h.choose x else w x

omit [Fintype X] in
theorem named (w : X → ℚ) (edge : Fin l → X → ℚ) (e : Fin l ↪ Fin k) (i : Fin l) (x : X) :
    atPlace w edge e (e i) x = w x * edge i x := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [atPlace,dif_pos h,e.injective h.choose_spec]

omit [Fintype X] in
theorem free (w : X → ℚ) (edge : Fin l → X → ℚ) (e : Fin l ↪ Fin k) (j : Fin k)
    (hj : j ∈ (univ.image e)ᶜ) (x : X) : atPlace w edge e j x = w x := by
  have h : ¬∃ i, e i = j := by simpa using hj
  rw [atPlace,dif_neg h]

omit [Fintype X] in
theorem places (w : X → ℚ) (edge : Fin l → X → ℚ) (e : Fin l ↪ Fin k) (p : Fin k → X) :
    (∏ j, w (p j)) * (∏ i, edge i (p (e i))) = ∏ j, atPlace w edge e j (p j) := by
  rw [← prod_compl_mul_prod (univ.image e) (fun j => w (p j)),
      ← prod_compl_mul_prod (univ.image e) (fun j => atPlace w edge e j (p j)),
      prod_image e.injective.injOn,prod_image e.injective.injOn,mul_assoc,← prod_mul_distrib]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j hj => (free w edge e j hj _).symm)
    (prod_congr rfl fun i _ => (named w edge e i _).symm)

theorem fixed (w : X → ℚ) (edge : Fin l → X → ℚ) (e : Fin l ↪ Fin k) :
    (∑ p : Fin k → X, (∏ j, w (p j)) * ∏ i, edge i (p (e i))) =
      (∑ x, w x)^(k-l) * ∏ i, ∑ x, w x * edge i x := by
  simp_rw [places]
  rw [← Fintype.prod_sum,← prod_compl_mul_prod (univ.image e),prod_image e.injective.injOn]
  apply congrArg₂ (· * ·)
  · have eq : (univ.image e)ᶜ.card = k-l := by
      rw [card_compl,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin,Fintype.card_fin]
    rw [← eq,← prod_const]
    exact prod_congr rfl fun j hj => sum_congr rfl fun x _ => free w edge e j hj x
  simp_rw [named]

#print axioms fixed
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
