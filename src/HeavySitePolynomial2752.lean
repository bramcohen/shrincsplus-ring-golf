import HeavySiteAcquire2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Purchase
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open BandSites
variable (L : Layout X) (t : Slot) (w : Root X) (P : X → ℚ)

open Sieve.Later Sieve.Columns.Fanout Uniform2752InteriorBandTariff

theorem polynomial_buy (dom : Dominates L t w)
    (onSite : ∀ x ∈ L.model.sitesOf t, L.donor x ≤ w.a x)
    (pos : ∀ x, 0 ≤ P x) (diff : t ≠ L.first)
    {D O : X} {S : Finset X} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : X → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Consts) (R : Transform.Rates) (m : Transform.Matched K R) (q c : ℕ)
    (check : Words.complete K q c = true)
    (fam : L.markers t = family k S (polynomial K q c))
    (same : ∀ U ∈ L.markers t, L.coeff t U =
      Sieve.Later.coeff K.weight (polynomial K q c) (shape k U))
    (y : List ℕ) (len : y.length = 10) (cap : ∀ i, (y.drop 2).getD i 0 ≤ R.unit)
    (h : 0 < Fees.numerator R (tariff K q c) y)
    (cd : L.coeff t {D} * P D ≤ (y.getD 0 0 : ℚ) / R.unit)
    (co : L.coeff t {O} * P O ≤ (y.getD 1 0 : ℚ) / R.unit)
    (pay : ∀ x ∈ S, P x ≤ Fees.price K.unit (y.drop 2) (kind (k x)))
    (ad : Fees.alpha R (tariff K q c) y 0 ≤ L.donor D)
    (ao : Fees.alpha R (tariff K q c) y 1 ≤ L.donor O)
    (am : ∀ x ∈ S, Fees.alpha R (tariff K q c) y (2+(kind (k x)).val) ≤ L.donor x)
    (cost : Fees.H R (tariff K q c) y ≤ w.H) : Covered w P := by
  refine physical L t w P dom onSite pos fun J => ?_
  let B (x : X) := P x * 2048
  have cancel (x : X) : B x / 2048 = P x := by unfold B; ring
  have pd : L.cost t B {D} ≤ (y.getD 0 0 : ℚ) / R.unit := by
    simpa only [Layout.cost,prod_singleton,cancel] using cd
  have po : L.cost t B {O} ≤ (y.getD 1 0 : ℚ) / R.unit := by
    simpa only [Layout.cost,prod_singleton,cancel] using co
  have bnd := L.priced_sel diff distinct hd ho d o k validAt inj K R m q c check fam same
    B (fun x => mul_nonneg (pos x) (by norm_num)) y len cap h pd po
    (fun x hx => by rw [cancel]; exact pay x hx) ad ao am J
  simp only [cancel] at bnd
  exact bnd.trans (mul_le_mul_of_nonneg_right cost (prod_nonneg fun x _ => L.donor0 x))
end Purchase

#print axioms Purchase.polynomial_buy
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
