import Std

namespace Uniform2754.SideEval.Wide

/-- The low digit is distance zero. Each step advances by one distance. -/
def ones (w n : Nat) := ((1 <<< (n*w))-1)/((1 <<< w)-1)

def distances (w n : Nat) :=
  ((n <<< (n*w)) - (ones w n <<< w)) / ((1 <<< w)-1)

def flags (o z : Nat) := (z &&& (o <<< 16)) >>> 16

def sub0 (o x y : Nat) :=
  let z := (o <<< 16) + x - y
  z &&& (flags o z * 65535)

def reduceW (o x : Nat) :=
  x - flags o (x + o*(65536-2049))*2049

def residue (w n : Nat) : Nat → Nat
  | 0 => reduceW (ones w n) (3074*ones w n-distances w n)
  | i+1 =>
    let o := ones w n
    reduceW o (reduceW o (2*residue w n i + 1024*o))

def hits (w n L j i : Nat) :=
  let o := ones w n
  let span := 2^(11-j+i)
  let width := L*2^i+1
  let a := reduceW o (residue w n i + o*(2049-span))
  let v := sub0 o (width*o) a
  let u := sub0 o (a + span*o) (2049*o)
  (v - sub0 o v (span*o)) + (u - sub0 o u (width*o))

def charge (w n L j : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,i,c =>
    if j ≤ i then c else
    let rest := sub0 (ones w n) c (hits w n L j i)
    ((c-rest) <<< (j-i)) + charge w n L j fuel (i+1) rest

def rates (w n L h c j : Nat) := charge w n L j h 0 (c*ones w n)

#print axioms rates
end Uniform2754.SideEval.Wide
