import Uniform2754LateWeightedWalk

/-! Fractions with positive, possibly unreduced denominators for the
kernel checks. Addition reuses common denominators. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

structure F where
  n : Int
  d : Nat
  pos : 0 < d

namespace F

def ofN (n : Nat) : F := ⟨n,1,by decide⟩

def times (a b : F) : F := ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.pos b.pos⟩

def plus (a b : F) : F :=
  if a.d == b.d then ⟨a.n+b.n,a.d,a.pos⟩ else
    let g := a.d.gcd b.d
    let u := a.d / g
    let v := b.d / g
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd b.pos (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_left _ a.pos)
    ⟨a.n*v+b.n*u,a.d*v,Nat.mul_pos a.pos hv⟩

def neg (a : F) : F := ⟨-a.n,a.d,a.pos⟩
def minus (a b : F) := a.plus b.neg

def power (a : F) (k : Nat) : F :=
  ⟨a.n^k,a.d^k,Nat.pow_pos a.pos⟩

def divN (a : F) (b : Nat) : F :=
  if h : 0 < b then ⟨a.n,a.d*b,Nat.mul_pos a.pos h⟩ else ofN 0

def le (a b : F) : Bool := decide (a.n*b.d ≤ b.n*a.d)
def hi (a b : F) := if a.le b then b else a

end F
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
