import Uniform2754HighSourceOrderedEventOrdSourceClock
import Uniform2754HighSourceOrderedEventOrdBillFields

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

structure Assignment where
  site : Nat → Site
  pick : Nat → Nat
  back : Nat → Nat

namespace Assignment
variable (r : Assignment) (c : Clock) (f : Bill.Fields)

def proper (a : Site) : Bool :=
  decide (2 ≤ a.G ∧ a.G ≤ 7 ∧ a.age < a.G ∧ 2^a.G ≤ a.tc ∧ a.tc < 2^a.G+2^a.G ∧
    1024 ≤ a.x ∧ a.x ≤ 1024 + 2^a.age)

def index (i : Nat) : Bool :=
  r.pick i < f.m && r.back (r.pick i) == i && proper (r.site i)

def allowed (i d : Nat) : Bool :=
  c.rate d (r.site (r.pick i)) false ≤ f.alpha i d &&
  c.rate d (r.site (r.pick i)) true ≤ f.beta i d

def failures {charges : Nat} (plans : Plans charges) :=
  acc (fun i => (if r.index f i then 0 else 1) +
    acc (fun d => if r.allowed c f i d then 0 else 1) 4) f.m +
  acc (fun d => if f.miss d ≤ c.unpaid plans r.site f.m d then 0 else 1) 4

#print axioms failures
end Assignment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
