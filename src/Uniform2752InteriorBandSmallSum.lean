import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false


section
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
end

variable {X : Type} [Fintype X] {k l : ℕ}


def cost (w : X → ℚ) (edge : Fin l → X → ℚ) (p : Fin k → X) (e : Fin l ↪ Fin k) :=
  (∏ j, w (p j)) * ∏ i, edge i (p (e i))

theorem ordered_sum (w : X → ℚ) (edge : Fin l → X → ℚ) :
    (∑ p : Fin k → X, ∑ e : Fin l ↪ Fin k, cost w edge p e) =
      (k.descFactorial l : ℚ) * ((∑ x, w x)^(k-l) * ∏ i, ∑ x, w x * edge i x) := by
  rw [sum_comm]
  simp only [cost,fixed,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul]

theorem small_bound (w : X → ℚ) (edge : Fin l → X → ℚ)
    (w0 : ∀ x, 0 ≤ w x) (e0 : ∀ i x, 0 ≤ edge i x)
    (F : Finset (Fin k → X)) (R : ℚ) (u : Fin l → ℚ)
    (freeCap : ∑ x, w x ≤ 3 * R)
    (namedCap : ∀ i, ∑ x, w x * edge i x ≤ (3 * 1024) * u i) :
    (∑ p ∈ F, ∑ e : Fin l ↪ Fin k, cost w edge p e) ≤
      (k.descFactorial l : ℚ) * ((3 * R)^(k-l) * ((3 * 1024)^l * ∏ i, u i)) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun p _ _ =>
    sum_nonneg fun e _ => show 0 ≤ cost w edge p e from
      mul_nonneg (prod_nonneg fun _ _ => w0 _) (prod_nonneg fun i _ => e0 i _))) ?_
  rw [ordered_sum]
  have sw := sum_nonneg (s := univ) (fun x _ => w0 x)
  have sn : ∀ i, 0 ≤ ∑ x, w x * edge i x :=
    fun i => sum_nonneg fun x _ => mul_nonneg (w0 x) (e0 i x)
  have namedLe := prod_le_prod (s := univ) (fun i _ => sn i) (fun i _ => namedCap i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at namedLe
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ sw freeCap _)
    namedLe (prod_nonneg fun i _ => sn i) (pow_nonneg (sw.trans freeCap) _)) (Nat.cast_nonneg _)

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
