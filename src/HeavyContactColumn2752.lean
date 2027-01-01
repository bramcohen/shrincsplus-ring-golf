import HeavyJointRecords2752
import HeavySinks2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Uniform2752.Heavy.Middle.Contact
variable {S L : Type} [Fintype L]

/-- RetainedContact (3) from the fixed-set record process, the
acquisitions and the individual sink prices. Here mass is π_S. -/
theorem contact_column (pre post : List (Root X)) (v : Root X)
    (E : X → X → Prop) (b P d : X → ℚ) (e : X → X → ℚ) (R : Finset X)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (he : ∀ x y, 0 ≤ e x y)
    (price : ∀ x, finalBase post (fun y => finalBase pre b y + d y) x ≤ P x)
    (ordinary : ∀ w ∈ pre ++ post, ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x)
    (first : jointHeads v P d) (common : ∀ w ∈ pre ++ v :: post, w.edge = e)
    (p : Plan) (n len : ℕ) (G mass β : ℚ) (hm : 0 ≤ mass) (hβ : 0 ≤ β)
    (f : Sinks p n ≃ ↥R)
    (guard : ∀ i, P (f (.inl i)).val ≤ G/2048)
    (arrive : ∀ z i, P (f (.inr ⟨z,i⟩)).val ≤
      (((p z).slots - (p z).incoming - i.val : ℕ) : ℚ)/2048)
    (F : Finset X → ℚ) (zero : ∀ A, ¬ Disjoint A R → F A ≤ 0)
    (cover : ∀ A, Disjoint A R → F A ≤ 0 ∨
      ∃ q : RecordProcess S L X E b e R A,
        F A ≤ q.total * (bits p * (mass * β / 2^len))) :
    integrate E (pre ++ v :: post).reverse F ≤
      (β * v.H) * (mass * (G/2048)^n * ((pre ++ post).map Root.H).prod) *
        (∏ z, (p z).rate) / 2^len := by
  have pos (x : X) : 0 ≤ P x :=
    (add_nonneg ((hb x).trans (finalBase_ge pre b x)) (hd x)).trans
      ((finalBase_ge post (fun y => finalBase pre b y + d y) x).trans (price x))
  have pu : 0 ≤ mass * β / 2^len := by positivity
  have bit : 0 ≤ bits p := prod_nonneg fun _ _ => by positivity
  apply (joint_records pre post v E b P d e R hb hd he price ordinary first common F _
    (mul_nonneg bit pu) zero cover).trans
  have hn : 0 ≤ ((pre ++ v :: post).map Root.H).prod :=
    List.prod_nonneg (fun x hx => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.hh)
  rw [← mul_assoc,mul_assoc _ (∏ y ∈ R, P y) (bits p)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sink_product R p n G f P (fun x _ => pos x) guard arrive) hn) pu).trans_eq
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  ring

#print axioms contact_column
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
