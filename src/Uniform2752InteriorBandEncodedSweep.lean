import Uniform2752InteriorBandChronology
import Uniform2752InteriorBandRanks

/-! Apply the mixed first-price table and the canonical ranks in
the full assignment sweep. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

open BandOrder
set_option maxHeartbeats 1600000

namespace Encoded
variable {g : Family ι} {J : Finset ι} {n : ℕ} {x : ι → Arc}
  {a : Small.FirstLists ι J x n}

theorem order (h : g.Encoded a) (sep : a.Separate) (size : ∀ S ∈ a.sets, (a.fixed S).card ≤ n) :
    ∀ m ∈ (g.layout w).model.Mon g.first, ∀ i ∈ m, ∀ j ∈ m,
      ((g.layout w).atSite i).role.date < ((g.layout w).atSite j).role.date → a.rank i < a.rank j :=
  h.earlier w a.ranked size (fun _ => sep.fixed) (fun _ => sep.sorted)

theorem sweep {Λ : Type} [Fintype Λ] {A D : Finset Slot} {H H' : Slot → ℚ}
    {fee earlyPrice latePrice : ℚ} {start c e : ℕ}
    (h : g.Encoded a) (sep : a.Separate) (size : ∀ S ∈ a.sets, (a.fixed S).card ≤ n)
    (bill : (g.layout w).Bill (A ∪ D))
    (orders : (g.layout w).model.Assignment (A ∪ insert g.first D) bill.b Λ)
    (q0 : 0 < Fintype.card Λ)
    (hyp : (g.layout w).model.Hyp H bill.price)
    (drop : ∀ t, (g.layout w).model.Discount H H' bill.price bill.Q t)
    (left : ∀ t ∈ A, t < g.first) (right : ∀ t ∈ D, g.first < t)
    (f0 : 0 ≤ fee) (paid : ∀ y, bill.basic y + bill.exits y +
      (g.layout w).transport (A ∪ D) (bill.upper y) y +
        (g.frame w).quote false ((g.layout w).atSite y) ≤ bill.price y)
    (prices : ∀ m ∈ a.markers, ∀ s ∈ m, bill.price s ≤
      (if (g.request s).role.date ≤ start+10 then earlyPrice else latePrice))
    (deduct : ∀ m ∈ a.markers, ∀ s ∈ m,
      (↑((if (g.request s).role.date ≤ start+10 then c else c-e) + a.rank s) : ℚ) ≤ bill.deduct s)
    (b : ℕ) (bd : ∀ S ∈ a.sets, h.catalog.menu.count S ≤ b)
    (rates : Rates)
    (pos : ∀ j ≤ 7, ∀ i ≤ b, ∀ R ∈ (h.catalog.menu.picks i).image restOf,
      ∀ s, 0 ≤ rates j i R s)
    (pay : ∀ i ≤ b, ∀ p ∈ h.catalog.menu.picks i, ∀ z ≤ a.k p.1,
      ∀ s ≤ 128, (i = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card →
        (Nat.choose (i+z) i : ℚ) *
          ((h.batch p.1).lists (firstPrice earlyPrice latePrice c e)).price z / 26^(i+z) ≤
          rates (min 7 (i+z)) i (restOf p) s)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), row h.catalog.menu rates j i ≤ fee) :
    orders.amount ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ D, H' t) * ∏ y ∈ (g.layout w).model.Y, bill.Q y / 2048)) := by
  rw [← h.mon_eq w] at prices deduct
  exact Frame.sweep (start := start) (c := c) (e := e)
    (earlyPrice := earlyPrice) (latePrice := latePrice)
    bill orders q0 hyp drop left right f0 paid
    (h.number w a.ranked size fun _ => sep.fixed) prices deduct
    (h.catalog.payment w hyp D _ fee b bd rates pos pay cap)

#print axioms order
#print axioms sweep
end Encoded

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
