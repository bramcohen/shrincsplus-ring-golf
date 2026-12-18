import Uniform2754OutsideTripleTensor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

/-- A helper need only meet one offered site. No independence among its offers
is used, and repeated matches are allowed. -/
theorem menuCore (k : Fin 3) {I : Type} (D : Finset I) (t : I → ℕ)
    (Q : I → Site → Prop) {d : ℕ} {m : ℚ} (hm : 0 ≤ m) (hd : D.card ≤ d)
    (cap : ∀ i ∈ D, marginal k (t i) ≤ m)
    (P : Ticket → Prop) (cover : ∀ x, P x → ∃ i ∈ D, Q i ((Event.path k x).site (t i)))
    (z : Terminal)
    (bound : ∀ i ∈ D, (avg fun x => if tag k x=z then
      Masks.ind (Q i ((Event.path k x).site (t i))) else 0) ≤
      (marginal k (t i) * (2050/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0)) :
    (avg fun x => if tag k x=z then Masks.ind (P x) else 0) ≤
      (d*m*(2050/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  let f := fun i x => if tag k x=z then Masks.ind (Q i ((Event.path k x).site (t i))) else 0
  let u := avg fun x => if tag k x=z then (1:ℚ) else 0
  have hu : 0 ≤ u := div_nonneg (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    (Nat.cast_nonneg _)
  have hf (i : I) (x : Ticket) : 0 ≤ f i x :=
    ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl
  calc
    _ ≤ avg (fun x => ∑ i ∈ D, f i x) := by
      apply avgMono
      intro x
      by_cases h : tag k x=z ∧ P x
      · obtain ⟨i,hi,good⟩ := cover x h.2
        have l := single_le_sum (f:=fun i => f i x) (fun j _ => hf j x) hi
        simpa only [f,if_pos h.1,Masks.ind,if_pos good,if_pos h.2] using l
      have zero : (if tag k x=z then Masks.ind (P x) else 0) = 0 := by
        by_cases ht : tag k x=z
        · simp [ht,Masks.ind,show ¬ P x from fun hx => h ⟨ht,hx⟩]
        exact if_neg ht
      rw [zero]
      exact sum_nonneg fun i _ => hf i x
    _ = ∑ i ∈ D, avg (f i) := by unfold avg; rw [sum_comm,sum_div]
    _ ≤ ∑ _i ∈ D, m*(2050/2048)*u := by
      apply sum_le_sum
      intro i hi
      exact (bound i hi).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap i hi) (by norm_num)) hu)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hm) (by norm_num)) hu

#print axioms menuCore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
