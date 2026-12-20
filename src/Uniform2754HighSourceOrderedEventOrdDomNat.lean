/-! Natural-number format for child-order certificates. A node records the two
outgoing edge indices. In a repeated interval it also records its exit index.
The persistent and transient nodes use different rational multipliers. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def G : Nat := 1000000000000

structure Row where
  x : Nat
  y : Nat
  z : Nat

structure Matrix where
  e : Row
  f : Row
  m : Row

structure Tag where
  old : Bool
  last : Bool
  seen : Bool
  hit : Bool
  deriving DecidableEq

structure Node where
  tag : Tag
  fast : Bool
  mat : Matrix
  no : Nat
  yes : Nat
  leave : Nat

abbrev Layer := List Node

structure Rates where
  s : Nat
  k : Nat

structure SiteData where
  base : Nat
  touch : Bool

def Tag.next (t : Tag) (h w : Bool) : Tag :=
  ⟨t.last, w, w || t.seen, (w && h) || t.hit⟩

def charge (r : Rates) (t : Tag) (h w : Bool) :=
  if w then r.s * (if t.old then 1 else 6) * (if h && !t.hit then 6 else 1) else G

def activityN (r : Rates) (v : Nat) (t : Tag) (w : Bool) :=
  v + if w || t.old then r.k else 0

def rowOK (v a b : Nat) (p q : Row) : Bool :=
  decide ((p.x + p.z) * G * a ≤ q.x * b) &&
  decide (p.x * 8628 * v * a ≤ q.y * 100000 * b) &&
  decide ((p.y + p.z) * v * a ≤ q.z * b)

def matOK (v a b : Nat) (p q : Matrix) : Bool :=
  rowOK v a b p.e q.e && rowOK v a b p.f q.f && rowOK v a b p.m q.m

def numerator (fast : Bool) : Nat := if fast then 499 else 50001
def denominator (fast : Bool) : Nat := if fast then 500 else 50000

def edge (r : Rates) (x : SiteData) (loop w : Bool) (p q : Node) : Bool :=
  decide (q.tag = p.tag.next x.touch w) &&
  (!(loop && q.fast) || p.fast) &&
  matOK (activityN r x.base p.tag w) (if loop then denominator q.fast else 1)
    (charge r p.tag x.touch w * (if loop then numerator q.fast else 1)) p.mat q.mat

def exitRow (a : Nat) (p q : Row) : Bool :=
  decide (p.x * a ≤ q.x * 100) && decide (p.y * a ≤ q.y * 100) &&
  decide (p.z * a ≤ q.z * 100)

def exitOK (p q : Node) : Bool :=
  let a := if p.fast then 15 else 102
  decide (p.tag = q.tag) && exitRow a p.mat.e q.mat.e &&
    exitRow a p.mat.f q.mat.f && exitRow a p.mat.m q.mat.m

def checkStep (r : Rates) (x : SiteData) (loop : Bool) (l l' : Layer) : Bool :=
  let dest := if loop then l else l'
  l.all fun p =>
    (dest[p.no]?.any (edge r x loop false p)) &&
    (dest[p.yes]?.any (edge r x loop true p)) &&
    (!loop || l'[p.leave]?.any (exitOK p))

def closeOK (a b : Bool) (l : Layer) : Bool :=
  l.all fun p =>
    !(p.tag.old == a && p.tag.last == b && p.tag.seen) ||
      decide (p.mat.e.x + p.mat.f.y + p.mat.m.z ≤ G)


structure Seed where
  tag : Tag
  mat : Matrix
  price : Nat

def start (a b : Bool) : Seed :=
  ⟨⟨a,b,false,false⟩, ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩, 1⟩

def advanceRow (v : Nat) (p : Row) : Row :=
  ⟨(p.x+p.z)*G*100000, p.x*8628*v, (p.y+p.z)*v*100000⟩

def seedStep (r : Rates) (p : Seed) (v : Nat) (w : Bool) : Seed :=
  let f := advanceRow (activityN r v p.tag w)
  ⟨p.tag.next false w, ⟨f p.mat.e, f p.mat.f, f p.mat.m⟩,
   p.price * (charge r p.tag false w * 100000)⟩

def seedRow (price extra : Nat) (p q : Row) : Bool :=
  decide (6*p.x*G ≤ q.x*price + extra*G) &&
  decide (6*p.y*G ≤ q.y*price) && decide (6*p.z*G ≤ q.z*price)

def seedOK (p : Seed) (q : Node) : Bool :=
  let extra := 5 * (G * 100000)^4
  decide (p.tag = q.tag) && seedRow p.price extra p.mat.e q.mat.e &&
    seedRow p.price 0 p.mat.f q.mat.f && seedRow p.price extra p.mat.m q.mat.m

def seeds (r : Rates) (l : Layer) (p : Seed) : List Nat → Bool
  | [] => l.any (seedOK p)
  | v :: vs => seeds r l (seedStep r p v false) vs && seeds r l (seedStep r p v true) vs


structure Profile where
  rates : Rates
  first : List Nat
  rest : List SiteData

def repeated (i : Nat) : Bool := i == 6 || i == 77

def siteAt (d : Profile) (i : Nat) := d.rest[i]?.getD ⟨0,false⟩

def layerAt (ls : List Layer) (i : Nat) := ls[i]?.getD []

def checked (d : Profile) (a b : Bool) (ls : List Layer) : Bool :=
  seeds d.rates (layerAt ls 0) (start a b) d.first &&
    (List.range 87).all (fun i => checkStep d.rates (siteAt d i) (repeated i)
      (layerAt ls i) (layerAt ls (i+1))) &&
    closeOK a b (layerAt ls 87)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
