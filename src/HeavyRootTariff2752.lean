import HeavyRootCap2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

open _root_.Uniform2752.Heavy.Middle.Contact

theorem integral (pre post : List (Root X)) (v : Root X)
    (E : X → X → Prop) (b P d : X → ℚ) (e : X → X → ℚ) (R : Finset X)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (price : ∀ x, finalBase post (fun y => finalBase pre b y + d y) x ≤ P x)
    (ordinary : ∀ w ∈ pre ++ post, ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x)
    (first : jointHeads v P d) (common : ∀ w ∈ pre ++ v :: post, w.edge = e)
    (u : ℚ) (hu : 0 ≤ u) :
    integrate E (pre ++ v :: post).reverse (cap E b e R u) ≤
      (((pre ++ v :: post).map Root.H).prod * ∏ x ∈ R, P x) * u := by
  let F := cap E b e R u
  let vs := pre ++ v :: post
  have cmp : ∀ A, F A ≤ cappedDirect E b e R A * u := fun _ => le_rfl
  have hflat : integrate E vs.reverse F ≤ flat E b e vs.reverse R * u := by
    simpa only [sum_singleton,flat] using
      integrate_le_sum E vs.reverse ({()} : Finset Unit) (fun _ => u)
        F (fun _ => cappedDirect E b e R) (by simpa only [sum_singleton] using cmp)
  have h := flat_le E b e vs.reverse hb (by simpa [vs] using common) R
  rw [List.reverse_reverse] at h
  exact hflat.trans (mul_le_mul_of_nonneg_right
    (h.trans (matching_joint pre post v b P d hb hd price ordinary first R)) hu)

theorem tariff (pre post : List (Root X)) (v : Root X)
    (E : X → X → Prop) (b P d : X → ℚ) (e : X → X → ℚ) (R : Finset X)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (price : ∀ x, finalBase post (fun y => finalBase pre b y + d y) x ≤ P x)
    (ordinary : ∀ w ∈ pre ++ post, ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x)
    (first : jointHeads v P d) (common : ∀ w ∈ pre ++ v :: post, w.edge = e)
    (p : Plan) (n len : ℕ) (G β : ℚ) (hβ : 0 ≤ β)
    (f : Sinks p n ≃ ↥R)
    (guard : ∀ i, P (f (.inl i)).val ≤ G/2048)
    (arrive : ∀ z i, P (f (.inr ⟨z,i⟩)).val ≤
      (((p z).slots - (p z).incoming - i.val : ℕ) : ℚ)/2048)
    : integrate E (pre ++ v :: post).reverse (cap E b e R (bits p * (β / 2^len))) ≤
      (β * v.H * (G/2048)^n) * ((pre ++ post).map Root.H).prod *
        (∏ z, (p z).rate) / 2^len := by
  have pos (x : X) : 0 ≤ P x :=
    (add_nonneg ((hb x).trans (finalBase_ge pre b x)) (hd x)).trans
      ((finalBase_ge post (fun y => finalBase pre b y + d y) x).trans (price x))
  have pu : 0 ≤ β / 2^len := by positivity
  have bit : 0 ≤ bits p := prod_nonneg fun _ _ => by positivity
  apply (integral pre post v E b P d e R hb hd price ordinary first common _
    (mul_nonneg bit pu)).trans
  have hn : 0 ≤ ((pre ++ v :: post).map Root.H).prod :=
    List.prod_nonneg (fun x hx => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.hh)
  rw [← mul_assoc,mul_assoc _ (∏ y ∈ R, P y) (bits p)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sink_product R p n G f P (fun x _ => pos x) guard arrive) hn) pu).trans_eq
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  ring


end Codes

#print axioms Codes.integral
#print axioms Codes.tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
