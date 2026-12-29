import Uniform2752InteriorBandBudget
import Uniform2752InteriorBandHeadFinish
import Uniform2752InteriorBandRank

/-! The ordinary bill omits the first slot. Its residual budget
pays the destination charge, independently of the dummy donor. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout.Bill
open Finset RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {L : Layout ι} {A D : Finset Slot}
    (bill : L.Bill (A ∪ D))

theorem split_budget (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ D, L.first < t)
    (direct : ι → ℚ) (paid : ∀ y, bill.basic y + bill.exits y +
      L.transport (A ∪ D) (bill.upper y) y + direct y ≤ bill.price y) (y : ι) :
    bill.b y + (∑ t ∈ A, L.model.Δ t y) + direct y +
      (∑ t ∈ D, L.model.Δ t y) ≤ bill.Q y := by
  have dis : Disjoint A D := disjoint_left.mpr fun t a d => lt_asymm (left t a) (right t d)
  have out : L.first ∉ A ∪ D := fun e => (mem_union.mp e).elim
    (fun a => lt_irrefl _ (left _ a)) (fun d => lt_irrefl _ (right _ d))
  have inc := L.incoming (A ∪ D) _ y (bill.offers y)
  rw [sum_union dis,firstFee,if_neg out,zero_add] at inc
  unfold b Q
  rw [max_eq_left (sub_nonneg.mpr (bill.fits y).2)]
  apply le_trans _ (le_max_left _ _)
  linarith [paid y]

theorem ranked_bound {Λ : Type} [Fintype Λ] {H H' : Slot → ℚ}
    (orders : L.model.Assignment (A ∪ insert L.first D) bill.b Λ) (q0 : 0 < Fintype.card Λ)
    (h : L.model.Hyp H bill.price) (drop : ∀ t, L.model.Discount H H' bill.price bill.Q t)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ D, L.first < t)
    (direct : ι → ℚ) (fee r : ℚ) (rank : ι → ℕ)
    (d0 : ∀ y, 0 ≤ direct y) (f0 : 0 ≤ fee)
    (paid : ∀ y, bill.basic y + bill.exits y +
      L.transport (A ∪ D) (bill.upper y) y + direct y ≤ bill.price y)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (cap : ∀ m ∈ L.model.Mon L.first, ∀ s ∈ m,
      bill.b s + (∑ t ∈ A, L.model.Δ t s) ≤ max (r - rank s) 0)
    (pay : ∀ c, L.model.ok D c → ∀ K ⊆ Model.nonheads L.model D c,
      ∑ cv ∈ univ.filter (Model.compat L.model L.first D c) with
        Model.heads (Model.nonheads L.model D c) cv = K,
        L.coeff L.first cv.1 * Model.falling r 2048 cv.1.card *
          ∏ y ∈ K, L.model.edge (cv.2 y) y ≤ fee * ∏ y ∈ K, direct y / 2048) :
    orders.amount ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ D, H' t) * ∏ y ∈ L.model.Y, bill.Q y / 2048)) := by
  have price0 : ∀ y, 0 ≤ bill.price y := by
    intro y
    have n : 0 ≤ ∑ t ∈ A ∪ D, L.model.Δ t y := sum_nonneg fun t _ => Model.Δ_nonneg h t y
    have pay0 := (add_le_add le_rfl (L.incoming _ _ y (bill.offers y))).trans (bill.paid y)
    exact (add_nonneg (add_nonneg ((bill.fits y).1.trans (bill.fits y).2)
      (bill.exits0 y)) n).trans pay0
  have hyp := h.discount (fun y => show 0 ≤ bill.Q y from le_max_right _ _)
    (fun y => max_le (sub_le_self _ (bill.fits y).1) (price0 y)) drop
  have b0 : ∀ y, 0 ≤ bill.b y := fun y => add_nonneg (le_max_right _ _) (bill.exits0 y)
  refine (orders.compare q0 h).trans (Model.staged hyp A D left right bill.b direct fee
    b0 d0 f0 (bill.split_budget left right direct paid) ?_)
  intro c ok
  exact Model.of_ranked h
    (fun s => add_nonneg (b0 s) (sum_nonneg fun t _ => Model.Δ_nonneg h t s))
    (fun cv hc => number _ (mem_filter.mp hc).2.1.1)
    (fun cv hc => cap _ (mem_filter.mp hc).2.1.1) (pay c ok)

#print axioms split_budget
#print axioms ranked_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout.Bill
