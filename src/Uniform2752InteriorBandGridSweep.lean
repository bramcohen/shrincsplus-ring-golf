import Uniform2752InteriorBandGridBill
import Uniform2752InteriorBandEncodedSweep

/-! Sweep the actual assignment order using the combined
physical short and long bills. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Encoded
open Finset BandSites Columns Large Large.Ref Large.Direct RootElim BandOrder
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] {g : Family ι} (w : Target)
    {J : Finset ι} {n : ℕ} {x : ι → Arc} {a : Small.FirstLists ι J x n}

theorem grid_sweep {Λ : Type} [Fintype Λ] {A D : Finset Slot} {H H' : Slot → ℚ}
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
    (b q : ℕ) (bd : ∀ S ∈ a.sets, h.catalog.menu.count S ≤ b)
    (valid : Supported h.catalog.menu q) (table : ℕ → (i : ℕ) → Prices q i)
    (pay : ∀ i ≤ b, ∀ p ∈ h.catalog.menu.picks i, ∀ z ≤ a.k p.1,
      (Nat.choose (i+z) i : ℚ) *
        ((h.batch p.1).lists (firstPrice earlyPrice latePrice c e)).price z / 26^(i+z) ≤
        (table (min 7 (i+z)) i).rate (restOf p) (code p).1)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), (table j i).bill ≤ fee) :
    orders.amount ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ D, H' t) * ∏ y ∈ (g.layout w).model.Y, bill.Q y / 2048)) := by
  rw [← h.mon_eq w] at prices deduct
  exact Frame.sweep (start := start) (c := c) (e := e)
    (earlyPrice := earlyPrice) (latePrice := latePrice)
    bill orders q0 hyp drop left right f0 paid
    (h.number w a.ranked size fun _ => sep.fixed) prices deduct
    (h.catalog.grid_bill w hyp D _ fee b q bd valid table pay cap)

#print axioms grid_sweep
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family.Encoded
