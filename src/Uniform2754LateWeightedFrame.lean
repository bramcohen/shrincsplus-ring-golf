import Uniform2754LateWeightedPoly
import Uniform2754LateWeightedSum

/-! Evaluate a date using integer numerators and positive denominators. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast
open Rank

structure Factors where
  U : F
  H : F
  Z : F

structure Table where
  L : F
  V : ℕ → Bool → ℕ → Bool → F

structure Frame where
  A : Factors
  r : Row
  t : ℕ
  D : Table
  k : ℕ
  p : Bool
  d : ℕ
  f : Bool

namespace Frame
variable (B : Frame)

def P := if B.t < B.r.start then B.D.L else F.ofN 1
def discounted := decide (B.r.last ≤ B.t+8) && !B.f

def ticketAt (i : ℕ) :=
  if i = 0 then (if B.r.last%4 = 0 then (F.ofN 1).plus B.A.Z else F.ofN 1)
  else if i = 1 then (if B.r.last = B.r.block then B.A.H else (F.ofN 1).plus B.A.H)
  else B.A.H

def go (n : ℕ) (p extra fresh : Bool) (a : Check) :=
  let on := setNow B.r B.t B.k extra fresh
  let next := if B.t%4 = 3 then 0 else streak B.d B.k n a
  let flag := if B.t%4 = 3 then false else B.f || on
  let price := (F.ofN (charge (B.t/4) B.d B.k (B.t == B.r.last) a)).divN base
  let close := if B.t%4 == 3 || B.t == B.r.last then
      (F.ofN (inflation (B.t/4))).divN 1000 else F.ofN 1
  let u := if on && !B.f then B.ticketAt (slot B.r B.t) else F.ofN 1
  ((price.times close).times u).times (B.D.V n p next flag)

def weight (n b : ℕ) :=
  ((B.P.power (B.k+2*B.p.toNat-n)).times (F.ofN b)).divN (2^(B.k+2))

def rateAt (date dist limit : ℕ) :=
  let lo := (F.ofN (point B.r.width date dist true)).divN unit
  let hi := (F.ofN (point B.r.width date dist false)).divN unit
  let ret := if age B.r B.t ≥ limit then hi else F.ofN 0
  if B.t < B.r.start then Line.mk lo (ret.times B.D.L.invPos)
  else Line.mk ((B.A.U.times lo).hi ret) (B.A.U.times hi)

def near (n : ℕ) :=
  ((B.P.times (B.go n false B.p true .skip)).plus (B.go (n+1) false B.p true .join)).divN 2

def far (n : ℕ) :=
  B.P.times (((B.go n false B.p true .skip).divN 2).plus
    ((B.go n false true true .leave).divN (2^(B.discounted && !B.p).toNat)))

def extra (i n y : ℕ) :=
  let a := (B.rateAt B.t 2049 9).poly y
  let b := (B.rateAt B.t 1024 9).poly y
  let c := (B.rateAt (B.t+1) 1024 8).cross (B.rateAt (B.t+1) 1023 8) y
  ((a.scale (B.near n)).add (b.scale (B.far n))).add
    (c.scale (if i = B.k then B.go n true B.p true .skip else F.ofN 0))

def mode (i m y : ℕ) :=
  let n := nextCount i m
  let b := multiplier4 B.p B.discounted m
  let idle := if idleOn B.r B.t B.k B.p m then
    B.go n false B.p false (idleTest B.r B.t B.k i B.p m) else F.ofN 0
  let q := Poly.const idle
  (if B.t == B.r.last then q else q.add (B.extra i n y)).scale (B.weight n b)

def survivor (i y : ℕ) :=
  if B.t == B.r.last && i != B.k then Poly.const (F.ofN 0) else
    Poly.sum (List.range (if B.p then 3 else 1)) (fun m => B.mode i m y)

def full (y : ℕ) :=
  Poly.sum (List.range (B.k+1)) fun i =>
    (B.survivor i y).scale (F.ofN (choose B.k i))

end Frame
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
