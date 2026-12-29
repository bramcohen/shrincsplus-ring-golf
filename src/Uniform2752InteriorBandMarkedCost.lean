import Uniform2752InteriorBandPriceMatch
import Uniform2752InteriorBandSiteWord

/-! The actual rounded allowances cover the rational selection
charge of every possible nonempty marker set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
set_option autoImplicit false

theorem marked_cost (K : Consts) (R : Rates) (m : Matched K R) (q c : ℕ)
    (y : List ℕ) (len : y.length = 10) (cap : ∀ i, (y.drop 2).getD i 0 ≤ R.unit)
    (h : 0 < Fees.numerator R (tariff K q c) y) (check : Words.complete K q c = true)
    {X : Type} (k : X → Key) (S : Finset X) (ne : S.Nonempty) (size : S.card ≤ 4) :
    Later.charge K.weight (polynomial K q c) (Fees.price K.unit (y.drop 2)) (shape k S) ≤
      Fees.H R (tariff K q c) y *
        ∏ x ∈ S, Fees.alpha R (tariff K q c) y (2+(kind (k x)).val) := by
  let v := y.drop 2
  let J := word k S
  have vl : v.length = 8 := by simp [v,len]
  have jl : J.length = S.card := by simp [J,word]
  have jp : 0 < J.length := jl.symm ▸ card_pos.mpr ne
  have up : ∀ i, v.getD i 0 ≤ (Fees.grouped v).getD (K.groups.getD i 0) 0 := by
    rw [m.groups]
    exact Fees.group_up v vl
  have small : ∀ i, (Fees.grouped v).getD i 0 ≤ K.unit := by
    rw [m.unit]
    exact Fees.group_le v vl R.unit cap
  rw [← word_shape k S,← word_product k S (fun i => Fees.alpha R (tariff K q c) y (2+i))]
  refine (rational_column K q c v (Fees.grouped v) J m.divides up small
    (m.unit.symm ▸ m.d) (m.weight.symm ▸ m.w) (m.common.symm ▸ m.m) check
    (word_regular k S) (List.ne_nil_of_length_pos jp) (jl.le.trans size)).trans ?_
  have e := rounded_column K R m q c y (J.map code) len (codes (word_regular k S))
    (by simpa using jp) (by simpa using jl.le.trans size) h
  rw [List.length_map] at e
  exact e

#print axioms marked_cost
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
