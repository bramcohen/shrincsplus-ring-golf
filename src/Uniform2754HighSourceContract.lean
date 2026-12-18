import Uniform2754HighSourceProject
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) {α : Type} [DecidableEq α]
structure Contract (s : Boxes n) (states : Finset α) where
  tag : Box n → α
  model : α → Box n
  maps : ∀ H ∈ s, tag H ∈ states
  certificate : ∀ H ∈ s, Projection k x i H (model (tag H))
  weight : Box n → ℚ
  paid : ∀ H, ∀ m : H ∈ s, (∏ a, (certificate H m).c a) ≤ weight H
  incoming : α → ℚ
  power : α → ℚ
  total : ∀ z ∈ states, (∑ H ∈ s.filter (fun H => tag H=z), weight H) ≤ incoming z
  price : ∀ z ∈ states, tailCost (suffix k n x i) (model z) ≤ power z

variable {k x i} {s : Boxes n} {states : Finset α}
theorem contraction (r : Contract k x i s states) :
    ∑ H ∈ s, tailCost (suffix k n x i) H ≤ ∑ z ∈ states, r.incoming z * r.power z := by
  rw [←sum_fiberwise_of_maps_to r.maps]
  apply sum_le_sum
  intro z hz
  let f := s.filter (fun H => r.tag H=z)
  have nn (H : Box n) (m : H ∈ f) : 0 ≤ r.weight H := by
    have a := (mem_filter.mp m).1
    exact (prod_nonneg (fun j _ => (r.certificate H a).nn j)).trans (r.paid H a)
  refine le_trans (b:= (∑ H ∈ f, r.weight H) * tailCost (suffix k n x i) (r.model z)) ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro H m
    obtain ⟨a,e⟩ := mem_filter.mp m
    rw [←e]
    exact (projected _ _ _ (r.certificate H a)).trans
      (mul_le_mul_of_nonneg_right (r.paid H a) (probNN _))
  exact mul_le_mul (r.total z hz) (r.price z hz) (probNN _)
    ((sum_nonneg nn).trans (r.total z hz))

theorem contractRoles (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (r : Contract k x i (frontRule k x i g hi f).yes states) :
    priceBoxes (roleRule k x i g hi f).yes ≤
      ∑ z ∈ states, r.incoming z * r.power z :=
  (splitRoles k x i g hi f).trans_le (contraction r)
#print axioms contractRoles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
