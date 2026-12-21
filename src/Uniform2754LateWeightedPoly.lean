import Uniform2754LateWeightedFraction

/-! Quadratic operations for the integer checker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

def F.invPos (x : F) :=
  if h : x.n.toNat > 0 then F.mk x.d x.n.toNat h else F.ofN 0

structure Poly where
  a : F
  b : F
  c : F

namespace Poly

def const (a : F) : Poly := ⟨a,F.ofN 0,F.ofN 0⟩

def add (q r : Poly) : Poly := ⟨q.a.plus r.a,q.b.plus r.b,q.c.plus r.c⟩

def scale (q : Poly) (v : F) : Poly := ⟨v.times q.a,v.times q.b,v.times q.c⟩

def eval (q : Poly) (x : Nat) : F :=
  q.a.plus ((F.ofN x).times (q.b.plus ((F.ofN x).times q.c)))

def reserve (q : Poly) (v e : F) : Poly :=
  let half := (e.power 2).divN 2
  ⟨v.minus q.a,(v.times (e.minus half)).minus q.b,(v.times half).minus q.c⟩

def check (q : Poly) (n i : Nat) :=
  let zero := F.ofN 0
  zero.le q.a && zero.le (q.eval n) && (q.c.le zero ||
    (zero.le (q.eval i) &&
      (i == 0 || (q.b.plus (((F.ofN (2*i)).minus (F.ofN 1)).times q.c)).le zero) &&
      (i >= n || zero.le (q.b.plus ((F.ofN (2*i+1)).times q.c)))))

def sum (l : List Nat) (f : Nat → Poly) :=
  (l.map f).foldr add (const (F.ofN 0))

end Poly

structure Line where
  plain : F
  old : F

def Line.poly (p : Line) (y : Nat) : Poly :=
  ⟨p.plain.times (F.ofN y),p.old.minus p.plain,F.ofN 0⟩

def Line.cross (p q : Line) (y : Nat) : Poly :=
  let u := p.poly y
  let v := q.poly y
  ⟨u.a.times v.a,(u.a.times v.b).plus (u.b.times v.a),u.b.times v.b⟩

end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
