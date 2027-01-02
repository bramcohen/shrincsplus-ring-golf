import HeavyContactSum2752

namespace Uniform2752.Heavy.Middle.Contact
open Finset
set_option autoImplicit false
noncomputable section

theorem falling_product (p l : ℕ) :
    (∏ i : Fin l, ((p-i.val : ℕ) : ℚ) / 2048) * (1/2)^l =
      (p.descFactorial l : ℚ) / 4096^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.prod_univ_castSucc,Nat.descFactorial_succ,Nat.cast_mul,pow_succ,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [mul_mul_mul_comm,ih]
    ring

abbrev Sinks (p : Plan) (n : ℕ) := Fin n ⊕ (Σ z : Fin 11, Fin (p z).extra)

def bits (p : Plan) : ℚ := ∏ z, (1/2 : ℚ)^(p z).extra

theorem sink_product {X : Type} (R : Finset X) (p : Plan) (n : ℕ) (G : ℚ)
    (f : Sinks p n ≃ ↥R) (P : X → ℚ) (pos : ∀ y ∈ R, 0 ≤ P y)
    (guard : ∀ i, P (f (.inl i)).val ≤ G/2048)
    (arrive : ∀ z i, P (f (.inr ⟨z,i⟩)).val ≤
      (((p z).slots - (p z).incoming - i.val : ℕ) : ℚ)/2048) :
    (∏ y ∈ R, P y) * bits p ≤ (G/2048)^n * ∏ z, (p z).rate := by
  have nn (i : Sinks p n) := pos _ (f i).property
  rw [← prod_attach,← Equiv.prod_comp f (fun y : ↥R => P y.val),
    Fintype.prod_sum_type,Fintype.prod_sigma,mul_assoc,bits,← prod_mul_distrib]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun z _ =>
    mul_nonneg (prod_nonneg fun i _ => nn (.inr ⟨z,i⟩)) (by positivity)) ?_
  · simpa using (prod_le_prod (s := univ) (fun i _ => nn (.inl i)) (fun i _ => guard i))
  · refine prod_le_prod (fun z _ =>
      mul_nonneg (prod_nonneg fun i _ => nn (.inr ⟨z,i⟩)) (by positivity)) ?_
    intro z _
    exact (mul_le_mul_of_nonneg_right
      (prod_le_prod (s := univ) (fun i _ => nn (.inr ⟨z,i⟩)) (fun i _ => arrive z i))
      (show 0 ≤ (1/2 : ℚ)^(p z).extra by positivity)).trans_eq
        (falling_product ((p z).slots - (p z).incoming) (p z).extra)
  · cases n with
    | zero => simp
    | succ n => exact pow_nonneg ((nn (.inl 0)).trans (guard 0)) _

#print axioms falling_product
#print axioms sink_product
end
end Uniform2752.Heavy.Middle.Contact
