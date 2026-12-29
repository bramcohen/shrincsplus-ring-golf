import Uniform2752InteriorBandActualSel
import Uniform2752InteriorBandMarkedCost

/-! Non-first ordinary selection paid by the computed price.
The site bounds are local incoming caps and outgoing allowances. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Sieve.Later Sieve.Columns.Fanout Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem priced_sel {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Consts) (R : Transform.Rates) (m : Transform.Matched K R) (q c : ℕ)
    (check : Words.complete K q c = true)
    (fam : L.markers t = family k S (polynomial K q c))
    (same : ∀ A ∈ L.markers t, L.coeff t A =
      Sieve.Later.coeff K.weight (polynomial K q c) (shape k A))
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    (y : List ℕ) (len : y.length = 10) (cap : ∀ i, (y.drop 2).getD i 0 ≤ R.unit)
    (h : 0 < Fees.numerator R (tariff K q c) y)
    (cd : L.cost t P {D} ≤ (y.getD 0 0 : ℚ) / R.unit)
    (co : L.cost t P {O} ≤ (y.getD 1 0 : ℚ) / R.unit)
    (pay : ∀ x ∈ S, P x / 2048 ≤ Fees.price K.unit (y.drop 2) (kind (k x)))
    (ad : Fees.alpha R (tariff K q c) y 0 ≤ L.donor D)
    (ao : Fees.alpha R (tariff K q c) y 1 ≤ L.donor O)
    (am : ∀ x ∈ S, Fees.alpha R (tariff K q c) y (2+(kind (k x)).val) ≤ L.donor x)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      Fees.H R (tariff K q c) y * ∏ x ∈ J, L.donor x := by
  let T := tariff K q c
  have h0 : 0 ≤ Fees.H R T y := by unfold Fees.H; positivity
  have single (i : ℕ) (hi : i < 2) := Fees.singleton_price R T y m.w m.d m.l m.a h (by omega) hi
  refine L.actual_sel diff distinct hd ho d o k validAt inj K.weight _ fam same P pos _ h0
    (Fees.price K.unit (y.drop 2)) (fun i => by unfold Fees.price; positivity) pay ?_ ?_ ?_ ?_ J
  · have zero : shape k ∅ = 0 := by funext i; simp [shape,counts,part]
    have fee := Fees.fee_bound K q c (y.drop 2) (m.unit.symm ▸ m.d) (m.weight.symm ▸ m.w) check
    rw [zero]
    refine (add_le_add (add_le_add cd co) fee).trans ?_
    rw [m.weight,m.unit]
    exact Fees.plain R T y m.w m.d m.l
  · exact cd.trans ((single (i := 0) (by decide)).trans (mul_le_mul_of_nonneg_left ad h0))
  · exact co.trans ((single (i := 1) (by decide)).trans (mul_le_mul_of_nonneg_left ao h0))
  intro A sub ne ext
  obtain ⟨B,hB,ab⟩ := ext
  rw [fam] at hB
  have size := (card_le_card ab).trans (mem_filter.mp hB).2.2.1
  refine (Transform.marked_cost K R m q c y len cap h check k A ne size).trans ?_
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => by unfold Fees.alpha; positivity)
    (fun x hx => am x (sub hx))) h0

#print axioms priced_sel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
