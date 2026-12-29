import Uniform2752InteriorBandFramePayment
import Uniform2752InteriorBandExclusion

/-! The full ordinary budget implies the falling-price cap on
every first marker. The incoming sum at that stage only uses the
roots earlier than the first slot. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open BandSites RootElim
noncomputable section
namespace Frame

variable {ι : Type} [Fintype ι] {f : Frame} {L : Layout ι} {x : ι → Arc}
  {S : Finset ι} {a : ι → ℚ} {y : ι}

open BandOrder

variable {A D : Finset Slot} {H H' : Slot → ℚ} {fee earlyPrice latePrice : ℚ}
    {rank : ι → ℕ} {start c e : ℕ} {triple : Bool}

theorem sweep {Λ : Type} [Fintype Λ] (bill : L.Bill (A ∪ D))
    (orders : L.model.Assignment (A ∪ insert L.first D) bill.b Λ) (q0 : 0 < Fintype.card Λ)
    (h : L.model.Hyp H bill.price) (drop : ∀ t, L.model.Discount H H' bill.price bill.Q t)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ D, L.first < t)
    (f0 : 0 ≤ fee) (paid : ∀ y, bill.basic y + bill.exits y +
      L.transport (A ∪ D) (bill.upper y) y + f.quote triple (L.atSite y) ≤ bill.price y)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (prices : ∀ m ∈ L.model.Mon L.first, ∀ s ∈ m,
      bill.price s ≤ (if (L.atSite s).role.date ≤ start+10 then earlyPrice else latePrice))
    (deduct : ∀ m ∈ L.model.Mon L.first, ∀ s ∈ m,
      (↑((if (L.atSite s).role.date ≤ start+10 then c else c-e) + rank s) : ℚ) ≤ bill.deduct s)
    (pay : f.Payment L D triple fee (firstPrice earlyPrice latePrice c e)) :
    orders.amount ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ D, H' t) * ∏ y ∈ L.model.Y, bill.Q y / 2048)) := by
  refine bill.ranked_bound orders q0 h drop left right (fun y => f.quote triple (L.atSite y))
    fee (firstPrice earlyPrice latePrice c e) rank (fun _ => quote_nonneg _ _ _) f0 paid number ?_ pay
  intro m hm s hs
  have inc : ∑ t ∈ A, L.model.Δ t s ≤ ∑ t ∈ A ∪ D, L.model.Δ t s :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun t _ _ => Model.Δ_nonneg h t s)
  refine ((add_le_add le_rfl inc).trans (bill.budget s)).trans ?_
  exact (max_le_max (sub_le_sub_left (deduct m hm s hs) _) le_rfl).trans
    (first_price (prices m hm s hs))

#print axioms sweep
end Frame
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
