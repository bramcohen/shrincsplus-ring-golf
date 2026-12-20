import Alias29FastRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill

open _root_.Alias29.FastRows

/-- At radix one the product controls every lane. At the large radix
it returns the coefficient used by the invoice. -/
structure Page where
  left : Nat → Nat → Nat
  right : Bool → Nat → Nat → Nat → Nat
  radix : Nat
  degree : Nat

namespace Page
variable (A : Page)

def fits (c i : Nat) : Bool :=
  decide (A.left 1 i * (A.right true 1 c i + A.right false 1 c i) < A.radix)

def defects (c : Nat) :=
  acc (fun i => if A.fits c i then 0 else 1) 16

def total (c : Nat) (sign : Bool) :=
  acc (fun i => A.left A.radix i * A.right sign A.radix c i /
    A.radix^A.degree % A.radix) 16

def passes (c T limit size : Nat) : Bool :=
  A.defects c == 0 &&
  decide (A.total c true * T ≤ limit * size + A.total c false * T)

def rejected (T : Nat) (limit size : Nat → Nat) :=
  acc (fun c => if A.passes c T (limit c) (size c) then 0 else 1) 17

#print axioms rejected
end Page
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Bill
