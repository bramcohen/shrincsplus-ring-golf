import Uniform2754HighSourceOrderedEventOrdSourceBand

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

structure Entry (get : Nat → Nat) where
  lo : Nat
  n : Nat
  upper : Nat
  valid : Band get upper lo n

namespace Entry
variable {get : Nat → Nat} (e : Entry get)

def includes (s b : Nat) : Bool :=
  decide (e.lo ≤ s) && decide (s+2^b ≤ e.lo+e.n)

def price (j : Nat) := field e.upper 49 j

theorem interval {s b : Nat} (h : e.includes s b = true) :
    e.lo ≤ s ∧ s+2^b ≤ e.lo+e.n := by
  simpa only [includes,Bool.and_eq_true,decide_eq_true_eq] using h

#print axioms interval
end Entry
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
