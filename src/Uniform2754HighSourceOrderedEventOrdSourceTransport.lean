import Uniform2754HighSourceOrderedEventOrdSourceFamily

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Clock
variable {c t : Clock}

structure Same (c t : Clock) : Prop where
  offset : 4*c.b+t.j = 4*t.b+c.j
  skip : c.skip = t.skip

theorem Same.g (h : c.Same t) (d : Nat) : c.g d = t.g d := by
  have ho := h.offset
  unfold Clock.g tick
  omega

theorem Same.early (h : c.Same t) (d : Nat) : c.tick d ≤ c.j ↔ t.tick d ≤ t.j := by
  have ho := h.offset
  unfold tick
  omega

theorem Same.rate (h : c.Same t) (d : Nat) (a : Site) (b : Bool) :
    c.rate d a b = t.rate d a b := by
  have ho := h.offset
  have hl : c.tick d < c.j ↔ t.tick d < t.j := by unfold tick; omega
  have he : c.tick d = c.j ↔ t.tick d = t.j := by unfold tick; omega
  simp only [Clock.rate,hl,he,free,h.skip,h.g]
  congr 1

#print axioms Same.rate
end Clock
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
