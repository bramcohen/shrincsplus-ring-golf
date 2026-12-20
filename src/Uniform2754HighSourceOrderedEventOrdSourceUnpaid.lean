import Uniform2754HighSourceOrderedEventOrdSourcePlane

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Plans
variable {charges : Nat} (plans : Plans charges)

def rowPrice (a : Site) (g j : Nat) :=
  if g < a.age+10 then price plans a g j else 0

def unpaid (sites : Nat → Site) (g j : Nat) : Nat → Nat
  | 0 => 2^48
  | n+1 => unpaid sites g j n * (2^48-rowPrice plans (sites n) g j) / 2^48

#print axioms unpaid
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
