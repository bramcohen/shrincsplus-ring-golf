import Uniform2752InteriorBandRatColumn
import Uniform2752InteriorBandGroupMax
import Uniform2752InteriorBandPriceAlgebra

/-! Matching the tariff and price parameters transports the
packed-column bound to the actual rounded ordinary price. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Grid Parts
open Uniform2752InteriorBandPrice (unpackMax)
set_option autoImplicit false

abbrev Rates := Uniform2752InteriorBandPrice.Consts

structure Matched (K : Consts) (R : Rates) : Prop where
  unit : K.unit = R.unit
  weight : K.weight = R.weight
  common : K.common = R.common
  shape : K.shape = R.shape
  groups : K.groups = [0,0,0,0,1,1,2,3]
  eight : R.shape.length = 8
  divides : Divides K
  d : 0 < R.unit
  w : 0 < R.weight
  m : 0 < R.common
  a : 0 < R.alpha
  p : 0 < R.prices
  l : 0 < R.cost

theorem rounded_column (K : Consts) (R : Rates) (matchK : Matched K R) (q c : ℕ)
    (y j : List ℕ) (len : y.length = 10) (valid : ∀ i ∈ j, i < 8)
    (pos : 0 < j.length) (cap : j.length ≤ 4)
    (h : 0 < Fees.numerator R (tariff K q c) y) :
    ratio K (y.drop 2) j * unpackMax (column K q c (j.length-1)) (Fees.grouped (y.drop 2)) ≤
      Fees.H R (tariff K q c) y * (j.map fun i => Fees.alpha R (tariff K q c) y (2+i)).prod := by
  let T := tariff K q c
  have e := Fees.scale_ge R T (Fees.grouped (y.drop 2)) _ h matchK.m
    (column_at K q c (j.length-1) (by omega))
  rw [Nat.sub_add_cancel pos] at e
  rw [ratio,matchK.common,matchK.weight,matchK.unit,matchK.shape]
  refine (Fees.clear_price _ _ _ _ _ _ _ _ _ _ matchK.m matchK.w matchK.d
    matchK.a matchK.p e).trans ?_
  exact mul_le_mul (Fees.charged R T y matchK.w matchK.d matchK.l)
    (Fees.markers R T y j len matchK.eight matchK.p matchK.a valid)
    (by positivity) (by unfold Fees.H; positivity)

#print axioms rounded_column
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
