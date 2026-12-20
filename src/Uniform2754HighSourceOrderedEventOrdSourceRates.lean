import Uniform2754HighSourceOrderedEventOrdSourcePlane

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

namespace Site
variable (a : Site)

def test (g k : Nat) (arrive : Bool) : Bool :=
  let lo := if g < a.G then a.tc / 2^(a.G-g) else a.tc * 2^(g-a.G)
  let hi := if g < a.G then a.tc / 2^(a.G-g) else (a.tc+1)*2^(g-a.G)-1
  let z := (a.x*2^k+2049-hi%2049)%2049
  let hit := fun d : Nat => decide ((d+2049-z)%2049 < 2^k+(hi-lo))
  if g < a.G then
    let bit := a.tc / 2^(a.G-(g+1)) % 2
    hit (if arrive then 1024+bit else 1025-bit)
  else hit 1024 || hit 1025

def units (g : Nat) (arrive : Bool) :=
  let k := g-a.age
  if a.age ≤ g ∧ k ≤ 10 then
    if a.test g k arrive then 2^(48-(k+arrive.toNat)) else 0
  else 0

def prior : Nat → Bool
  | 0 => false
  | g+1 => prior g || decide (0 < a.units g false + a.units g true)

def rate (g : Nat) (free : Bool) (arrive : Bool) :=
  let pad := if free then 2^(38-arrive.toNat) else 0
  if a.age+10 < g then pad
  else if a.prior g then max pad (a.units g arrive)
  else a.units g arrive

#print axioms units
end Site
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
