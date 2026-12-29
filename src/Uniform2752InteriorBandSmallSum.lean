import Uniform2752InteriorBandSmall

/-! Named positions contribute the descending factorial. The
unnormalized bound is valid also for zero residual cells. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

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

#print axioms ordered_sum
#print axioms small_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
