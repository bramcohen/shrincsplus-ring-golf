import Uniform2754OutsideTripleRepairFree
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

private theorem collapse {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (g : A → ℚ) (F : B → ℚ) :
    (∑ z, (∑ x, if f x=z then g x else 0) * F z) = ∑ x, g x * F (f x) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

private theorem fibres {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    (f : A → B) (P : A → Prop) (F : B → ℚ) (pos : ∀ z, 0 ≤ F z) (ρ : ℚ)
    (h : ∀ z, (avg fun x => if f x=z then Masks.ind (P x) else 0) ≤
      ρ * avg (fun x => if f x=z then (1:ℚ) else 0)) :
    (∑ x, if P x then F (f x) else 0) ≤ ρ * ∑ x, F (f x) := by
  have rate (z) := mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos :
      (0:ℚ) < Fintype.card A)).mp (by
        unfold avg at h
        rw [mul_div_assoc]
        exact h z : (∑ x, if f x=z then Masks.ind (P x) else 0) / (Fintype.card A : ℚ) ≤
          (ρ * (∑ x, if f x=z then (1:ℚ) else 0)) / (Fintype.card A : ℚ))) (pos z)
  have a := sum_le_sum (s:=univ) (fun z _ => rate z)
  simp only [mul_assoc ρ,←mul_sum,collapse] at a
  simpa only [Masks.ind,ite_mul,one_mul,zero_mul] using a

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {B : Type} [Fintype B] [DecidableEq B]
    {f : Ticket → B} {ρ : ℚ}

private theorem evalAt (g : Unit → Ticket → ℚ) (z : B) :
    massAt g f () z = avg (fun x => if f x=z then g () x else 0) := by
  unfold massAt
  congr 1
  funext x
  by_cases h : f x=z <;> simp only [h,if_true,if_false]

theorem localOther (h : OneRate k t r f ρ) (i j : Fin n) (ne : j ≠ i)
    (F : Ticket → (Fin n → B) → ℚ) (pos : ∀ x z, 0 ≤ F x z)
    {e : Token} (he : e ∈ tokens) :
    Local k t r (fun a => F (a i) (f ∘ a)) j e ρ := by
  intro a
  have eq (x : Ticket) : f ∘ update a j x = update (f ∘ a) j (f x) := by
    funext l
    by_cases b : l=j
    · subst l; simp
    simp [update_of_ne b]
  simp only [update_of_ne ne.symm,eq]
  refine fibres f (At k t r e) (fun z => F (a i) (update (f ∘ a) j z))
    (fun _ => pos _ _) ρ ?_
  intro z
  have v := h e he z
  rw [evalAt,evalAt] at v
  exact v

#print axioms localOther
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
