import Uniform2754HighSourceOrderedEventOrdSourceSelection

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

structure Plane (d k t charges : Nat) where
  rows : Rows d k t charges 0 2049
  sel : Selection rows.get

structure Site where
  age : Nat
  x : Nat
  tc : Nat
  G : Nat

namespace Site
variable (a : Site)

def shift (g : Nat) := g+1-a.G

def base (g : Nat) :=
  if g < a.G then
    let v := a.tc / 2^(a.G-(g+1))
    2*(v/2)+1-v%2
  else a.tc*2^(a.shift g)

def start (g : Nat) :=
  let d := a.age-(g+1)
  let k := g+1-a.age
  (a.base g * 2^d + 2049 - (a.x*2^k)%2049)%2049

def gap (g : Nat) := g+6-a.age

end Site

abbrev Plans (charges : Nat) :=
  (z : Fin 16) → Plane (5-z.val) (z.val-5) (11-(z.val-5)) charges

namespace Plans
variable {charges : Nat} (plans : Plans charges) (a : Site)

def selected (g : Nat) :=
  ((plans ⟨a.gap g % 16,Nat.mod_lt _ (by decide)⟩).sel.choose (a.start g) (a.shift g))

def valid (g : Nat) := (selected plans a g).includes (a.start g) (a.shift g)

def price (g j : Nat) := (selected plans a g).price j

#print axioms price
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
