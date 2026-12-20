import Uniform2754HighSourceOrderedEventOrdBillFour
import Uniform2754HighSourceOrderedEventOrdBillFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

def testDay (p i d : Nat) := d != p && Raw.marked i d

structure Fields where
  D : Nat
  m : Nat
  p : Nat
  q : Nat
  alpha : Nat → Nat → Nat
  beta : Nat → Nat → Nat
  miss : Nat → Nat
  F : Nat
  fees : Nat → Nat
  R : Nat
  B : Nat
  tail : Nat → Nat
  words : Nat → Nat → Nat

namespace Fields
variable (a : Fields)

def x (r i : Nat) :=
  marker a.D a.m r a.alpha a.beta a.miss (testDay a.p i)

def weights := feeWeight a.F a.fees a.p a.q a.m

def page := pricePage a.m a.R a.B a.x a.tail a.words a.weights

def denom (t : Nat) := size a.D a.m t a.F a.p a.q a.m

#print axioms page
end Fields
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
