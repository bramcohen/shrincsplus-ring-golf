import Uniform2752InteriorBandLayout

/-! Apply the two direct transport rates and keep the actual reachable
marker edges. The first root has its own allowance. The basic deduction
is taken before adding the exit allowance and incoming prices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites
open Finset RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

def rate (x y : Site) : ℚ :=
  let terminal := decide (y.role = .guard)
  match x.role with
  | .direct t => directRate terminal (y.role.date - t.val)
  | .outer t => outerRate terminal (y.role.date - t.val)
  | _ => excess x y

theorem rate_bound (x y : Site) : excess x y ≤ rate x y := by
  unfold rate
  dsimp only
  split
  · exact direct_bound (by assumption)
  · exact outer_bound (by assumption)
  all_goals exact le_rfl

namespace Layout
variable {ι : Type} [Fintype ι] (L : Layout ι)

/-- A slot may be suppressed if the flag proves it is absent. At
a present slot the kernel may round donor prices up. -/
def transport (I : Finset Slot) (upper : ι → ℚ) (y : ι) : ℚ :=
  ∑ t ∈ I.erase L.first, ∑ x ∈ L.model.sitesOf t,
    upper x * rate (L.atSite x) (L.atSite y)

def firstFee (I : Finset Slot) (y : ι) : ℚ :=
  if L.first ∈ I then L.model.Δ L.first y else 0

theorem incoming (I : Finset Slot) (upper : ι → ℚ) (y : ι)
    (offers : ∀ t ∈ I.erase L.first, ∀ x ∈ L.model.sitesOf t, L.donor x ≤ upper x) :
    ∑ t ∈ I, L.model.Δ t y ≤ L.firstFee I y + L.transport I upper y := by
  have rest : ∑ t ∈ I.erase L.first, L.model.Δ t y ≤ L.transport I upper y := by
    refine sum_le_sum fun t ht => sum_le_sum fun x hx => ?_
    exact mul_le_mul (offers t ht x hx) (rate_bound (L.atSite x) (L.atSite y))
      (excess_nonneg _ _) ((L.donor0 x).trans (offers t ht x hx))
  unfold firstFee
  split
  · rename_i mem
    rw [← add_sum_erase I _ mem]
    exact add_le_add le_rfl rest
  · rename_i out
    rw [zero_add]
    rwa [erase_eq_of_notMem out] at rest

/-- All prices are in numerator units over 2048. -/
structure Bill (I : Finset Slot) where
  basic : ι → ℚ
  exits : ι → ℚ
  deduct : ι → ℚ
  upper : ι → ι → ℚ
  price : ι → ℚ
  fits : ∀ y, 0 ≤ deduct y ∧ deduct y ≤ basic y
  exits0 : ∀ y, 0 ≤ exits y
  offers : ∀ y, ∀ t ∈ I.erase L.first, ∀ x ∈ L.model.sitesOf t, L.donor x ≤ upper y x
  paid : ∀ y, basic y + exits y + (L.firstFee I y + L.transport I (upper y) y) ≤ price y

namespace Bill
variable {L} {I : Finset Slot} (bill : L.Bill I)

def b (y : ι) := max (bill.basic y - bill.deduct y) 0 + bill.exits y
def Q (y : ι) := max (bill.price y - bill.deduct y) 0

theorem budget (y : ι) :
    bill.b y + ∑ t ∈ I, L.model.Δ t y ≤ bill.Q y := by
  have pay := (add_le_add le_rfl (L.incoming I _ y (bill.offers y))).trans (bill.paid y)
  unfold b Q
  rw [add_assoc]
  exact Labels.deduct_basic (bill.fits y).2 (by rwa [← add_assoc])

theorem bound {Λ : Type} [Fintype Λ] {H H' : Slot → ℚ}
    (orders : L.model.Assignment I bill.b Λ) (q0 : 0 < Fintype.card Λ)
    (h : L.model.Hyp H bill.price) (drop : ∀ t, L.model.Discount H H' bill.price bill.Q t) :
    orders.amount ≤ (∏ t ∈ I, H' t) * ∏ y ∈ L.model.Y, bill.Q y / 2048 := by
  have price0 : ∀ y, 0 ≤ bill.price y := by
    intro y
    have n : 0 ≤ ∑ t ∈ I, L.model.Δ t y := sum_nonneg fun t _ => Model.Δ_nonneg h t y
    have pay := (add_le_add le_rfl (L.incoming I _ y (bill.offers y))).trans (bill.paid y)
    exact (add_nonneg (add_nonneg ((bill.fits y).1.trans (bill.fits y).2)
      (bill.exits0 y)) n).trans pay
  exact orders.bound q0 h (fun _ => le_max_right _ _)
    (fun y => max_le (sub_le_self _ (bill.fits y).1) (price0 y)) drop
    (fun y => add_nonneg (le_max_right _ _) (bill.exits0 y)) bill.budget

#print axioms budget
#print axioms bound
end Bill
end Layout
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites
