import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleSparsePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
noncomputable section
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
noncomputable section
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

/-- A helper need only meet one offered site. No independence among its offers
is used, and repeated matches are allowed. -/
theorem menuCover (k : Fin 3) {I : Type} (D : Finset I) (t : I → ℕ)
    (Q : I → Site → Prop) {d : ℕ} {m : ℚ} (hm : 0 ≤ m) (hd : D.card ≤ d)
    (ht : ∀ i ∈ D, t i ≤ 29) (cap : ∀ i ∈ D, marginal k (t i) ≤ m)
    (single : ∀ i ∈ D, ∀ x y, Q i x → Q i y → x=y)
    (P : Ticket → Prop) (cover : ∀ x, P x → ∃ i ∈ D, Q i ((Event.path k x).site (t i)))
    (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind (P x) else 0) ≤
      (d*m*(2050/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0) :=
  menuCore k D t Q hm hd cap P cover z
    (fun i hi => sparsePoint k (ht i hi) (Q i) (single i hi) z)

theorem menuBound (k : Fin 3) {I : Type} (D : Finset I) (t : I → ℕ)
    (Q : I → Site → Prop) {d : ℕ} {m : ℚ} (hm : 0 ≤ m) (hd : D.card ≤ d)
    (ht : ∀ i ∈ D, t i ≤ 29) (cap : ∀ i ∈ D, marginal k (t i) ≤ m)
    (single : ∀ i ∈ D, ∀ x y, Q i x → Q i y → x=y) (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind
      (∃ i ∈ D, Q i ((Event.path k x).site (t i))) else 0) ≤
      (d*m*(2050/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0) :=
  menuCover k D t Q hm hd ht cap single _ (fun _ h => h) z

theorem fourBound (k : Fin 3) (T : Fin 4 → ℕ) (ht : ∀ c, T c ≤ 29)
    (hm : ∀ c, Returns.marginal k (T c) ≤ (1:ℚ)/2048) (Q : Fin 4 → Site → Prop)
    (single : ∀ c x y, Q c x → Q c y → x=y) (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind
      (∃ c, Q c ((Event.path k x).site (T c))) else 0) ≤
      (4 / 2048 * (2050/2048) : ℚ) * (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  have l := menuBound k univ T Q (d:=4) (m:=(1:ℚ)/2048) (by norm_num) (by simp)
    (fun i _ => ht i) (fun i _ => hm i) (fun i _ => single i) z
  simp only [mem_univ,true_and] at l
  rw [show (4 / 2048 : ℚ) = (↑(4:ℕ):ℚ)*(1/2048) by norm_num]
  exact l

theorem threeBound (k : Fin 3) (T : Fin 4 → ℕ) (ht : ∀ c, T c ≤ 29)
    (hm : ∀ c, Returns.marginal k (T c) ≤ (1:ℚ)/2048) (Q : Fin 4 → Site → Prop)
    (single : ∀ c x y, Q c x → Q c y → x=y) (same : T 3 = T 1)
    (dup : ∀ x, Q 3 x → Q 1 x) (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind
      (∃ c, Q c ((Event.path k x).site (T c))) else 0) ≤
      (3 / 2048 * (2050/2048) : ℚ) * (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  rw [show (3 / 2048 : ℚ) = (↑(3:ℕ):ℚ)*(1/2048) by norm_num]
  refine menuCover k (univ.erase (3:Fin 4)) T Q (d:=3) (m:=(1:ℚ)/2048) (by norm_num)
    (by decide) (fun i _ => ht i) (fun i _ => hm i) (fun i _ => single i)
    (fun x => ∃ c, Q c ((Event.path k x).site (T c))) ?_ z
  rintro x ⟨c,hc⟩
  by_cases e : c=3
  · subst c
    rw [same] at hc
    exact ⟨1, by decide, dup _ hc⟩
  exact ⟨c,mem_erase.mpr ⟨e,mem_univ _⟩,hc⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
