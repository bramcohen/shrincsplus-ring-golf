import Uniform2754HighSourceOrderedEventOrdSourceTransport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Clock

def conditional (c : Clock) (i : Nat) (a : Site) (b : Bool) :=
  max (c.rate i a b)
    (if c.tick i + 9 ≤ c.j+1+a.age then (if b then 0 else 2^48)
     else if c.j+1+a.age ≤ c.tick i then
       let g := c.g i
       let free := c.free i
       max (a.rate g free b)
         (if g = a.age+11 ∧ free then 2^(39-b.toNat)
          else if a.prior g then 2*a.units g b else 0)
     else 0)

theorem Same.conditional {c t : Clock} (h : c.Same t) (d : Nat) (a : Site) (b : Bool) :
    c.conditional d a b = t.conditional d a b := by
  have ho := h.offset
  have he : c.tick d+9 ≤ c.j+1+a.age ↔ t.tick d+9 ≤ t.j+1+a.age := by unfold tick; omega
  have hl : c.j+1+a.age ≤ c.tick d ↔ t.j+1+a.age ≤ t.tick d := by unfold tick; omega
  simp only [Clock.conditional,h.rate,he,hl,h.g,free,h.skip]
  congr 3

#print axioms Same.conditional
end Clock
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
