import Uniform2754HighSourceOrderedEventOrdSourceRates
import Uniform2754HighSourceOrderedEventOrdSourceUnpaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

/-- The marker clock starts at day j+1. skip is the unclipped cutoff plus one. -/
structure Clock where
  j : Nat
  b : Nat
  skip : Nat
  q : Nat

namespace Clock
variable (c : Clock)

def tick (d : Nat) := 4*c.b+d

def g (d : Nat) := c.tick d - (c.j+1)

def free (d : Nat) := decide (c.skip ≤ d)

def column (d : Nat) := if d+1 < c.skip then 0 else c.q-28

def rate (d : Nat) (a : Site) (arrive : Bool) :=
  if c.tick d < c.j then
    if c.free d && !arrive then 2^38 else 0
  else if c.tick d = c.j then 0
  else a.rate (c.g d) (c.free d) arrive

def unpaid {charges : Nat} (plans : Plans charges) (sites : Nat → Site) (m d : Nat) :=
  if c.tick d ≤ c.j then 2^48
  else Plans.unpaid plans sites (c.g d) (c.column d) m

#print axioms unpaid
end Clock
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
