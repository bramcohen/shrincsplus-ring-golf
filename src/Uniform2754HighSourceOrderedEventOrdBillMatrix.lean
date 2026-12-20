import Uniform2754HighSourceOrderedEventOrdBillCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

open _root_.Alias29.FastRows

def expand (R w B : Nat) (up : Bool) :=
  acc (fun j => (w / R^j % R + up.toNat) * B^j) 17

def column (R w B : Nat) (up : Bool) (magnitude : Nat) :=
  if magnitude = 0 then 0 else expand R w B up * magnitude

def extend (m B : Nat) (tail : Nat → Nat) :=
  acc (fun i => tail (min 16 (m+16-i)) * B^i) (m+16+1)

def pricePage (m R B : Nat) (X : Nat → Nat → Nat) (tail : Nat → Nat)
    (words : Nat → Nat → Nat) (weight : Bool → Nat → Nat → Nat) : Page where
  left := fun r i => X r i * extend m r tail
  right := fun b r c i => column R (words c i) r b (weight b c i)
  radix := B
  degree := m+16

#print axioms pricePage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
