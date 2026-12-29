import Uniform2752InteriorBandFeeList
import Uniform2752InteriorBandRootFactor

/-! Read the numerator, scaling factor and rounded allowances
from the actual price routine. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandValue Uniform2752InteriorBandPrice
set_option autoImplicit false

def grouped (v : List ℕ) :=
  [maxList (v.take 4),maxList ((v.drop 4).take 2),v.getD 6 0,v.getD 7 0]

def numerator (K : Consts) (T : Tariff) (y : List ℕ) :=
  cdiv (sumFees (y.drop 2) T) 12 + (y.getD 0 0 + y.getD 1 0) * K.weight * K.unit^3

def multiplier (K : Consts) (T : Tariff) (y : List ℕ) :=
  scale K T (grouped (y.drop 2)) (numerator K T y)

def directRate (K : Consts) (h a : ℕ) := cdiv (a * K.alpha * K.weight * K.unit^3) h

def markerRate (K : Consts) (f : ℕ) (p : ℕ × ℕ) := cdiv (p.1*p.2*f) K.prices

theorem result (K : Consts) (T : Tariff) (y : List ℕ) :
    Uniform2752InteriorBandPrice.price K T y =
    ((y.take 2).map (directRate K (numerator K T y)) ++
      (K.shape.zip (y.drop 2)).map (markerRate K (multiplier K T y)),
      cdiv (numerator K T y * K.cost) (K.weight * K.unit^4)) := rfl

theorem direct_at (K : Consts) (T : Tariff) (y : List ℕ) (len : 2 ≤ y.length)
    (i : ℕ) (hi : i < 2) :
    (Uniform2752InteriorBandPrice.price K T y).1.getD i 0 =
      directRate K (numerator K T y) (y.getD i 0) := by
  rw [result]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_map,
      List.getElem?_take_of_lt hi,List.getElem?_eq_getElem (hi.trans_le len)]
  rfl

theorem marker_at (K : Consts) (T : Tariff) (y : List ℕ) (len : y.length = 10)
    (shape : K.shape.length = 8) (i : ℕ) (hi : i < 8) :
    (Uniform2752InteriorBandPrice.price K T y).1.getD (2+i) 0 =
      markerRate K (multiplier K T y) (K.shape.getD i 0,(y.drop 2).getD i 0) := by
  rw [result]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [len])]
  simp [len,shape,hi]

#print axioms direct_at
#print axioms marker_at
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
