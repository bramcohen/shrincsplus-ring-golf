import Uniform2754HighSourceOrderedEventOrdPackTest

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

def day (p c : Nat) := if 16 ≤ c then 4 else p

def power (p q m c : Nat) :=
  if 16 ≤ c then 0 else if p = 4 then 0 else (q-m)*p

def factor (F : Nat) (fee : Nat → Nat) (p c i d : Nat) : Int :=
  let a : Int := if day p c = d then 0 else F
  if Raw.marked i d then (fee d : Int)-a else a

def signedFee (F : Nat) (fee : Nat → Nat) (p q m c i : Nat) : Int :=
  let f := factor F fee p c i
  (2046:Int)^power p q m c * (f 0 * f 1 * f 2 * f 3)

def feeWeight (F : Nat) (fee : Nat → Nat) (p q m : Nat) (b : Bool) (c i : Nat) :=
  let x := signedFee F fee p q m c i
  if b then x.toNat else (-x).toNat

def size (D n t F p q m c : Nat) :=
  D^4 * ((2*D)^4)^n * (t * (2045^(power p q m c) * F^4))

#print axioms feeWeight
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
