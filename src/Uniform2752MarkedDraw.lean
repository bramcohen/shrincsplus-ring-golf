import Uniform2752MarkedSites
import Uniform2752MarkedResolve
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem site_rate {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
    (auth : Authentic p key) (S : Finset X) (s n : ℕ) (h : s+n ≤ 44)
    (a b : Site) (left : ∀ x ∈ S, (p x).site s = a)
    (right : ∀ x ∈ S, (p x).site (s+n) = b)
    {d e : ℕ} (first : ceiling (u*2^s) * d ≤ u*2^s)
    (second : ceiling (2^n) * e ≤ 2^n) :
    S.card * (d*e) ≤ u*2^44 := by
  refine (Nat.mul_le_mul_right _ (site_count auth S s n h a b left right)).trans ?_
  calc
    _ = (ceiling (u*2^s) * d) * (ceiling (2^n) * e) * 2^(44-(s+n)) := by ac_rfl
    _ ≤ u*2^s * 2^n * 2^(44-(s+n)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul first second)
    _ = _ := by rw [mul_assoc u, ← pow_add, mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private theorem lift_rate {T X Y : Type} [Fintype T] [Fintype X] [Fintype Y]
    (f : T ≃ X × Y) (S : Finset T) (A : Finset X) {d : ℕ}
    (sub : ∀ x ∈ S, (f x).1 ∈ A) (cap : A.card * d ≤ Fintype.card X) :
    S.card * d ≤ Fintype.card T := by
  have count : S.card ≤ (A ×ˢ (univ : Finset Y)).card :=
    card_le_card_of_injOn f (fun x hx => mem_product.mpr ⟨sub x hx,mem_univ _⟩)
      f.injective.injOn
  rw [card_product,card_univ] at count
  rw [Fintype.card_congr f,Fintype.card_prod]
  refine (Nat.mul_le_mul_right d count).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cap

theorem ticket_rate (k : Fin 3) (S : Finset Ticket) (s n : ℕ) (h : s+n ≤ 44)
    (a b : Site) (left : ∀ x ∈ S, (Event.path k x).site s = a)
    (right : ∀ x ∈ S, (Event.path k x).site (s+n) = b)
    {d e : ℕ} (first : ceiling (Event.width k*2^s) * d ≤ Event.width k*2^s)
    (second : ceiling (2^n) * e ≤ 2^n) :
    S.card * (d*e) ≤ Fintype.card Ticket := by
  let A := S.image (fun x => (draw k x).1)
  refine lift_rate (draw k) S A (fun x hx => mem_image_of_mem _ hx) ?_
  rw [coreSize]
  refine site_rate (canonical k) A s n h a b ?_ ?_ first second
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (drawSite k x s (by omega)).trans (left x hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (drawSite k x (s+n) h).trans (right x hx)

#print axioms ticket_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
