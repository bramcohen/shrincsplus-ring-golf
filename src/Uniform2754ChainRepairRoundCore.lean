import Alias29PinAllScalar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open _root_.Alias29

abbrev Sheet := Nat → Nat → Nat

abbrev Profile := Nat → Nat → Nat → Nat

def U : Nat := 2^128

def ceilQ (m d : Nat) := (m+d-1)/d

def total (F : Profile) : Sheet := fun k h =>
  FastRows.acc (fun d => FastEnd.comb h d * F (k+h) k d) (h+1)

def alloc (t : Sheet) (N : Nat) :=
  FastRows.acc (fun i => FastEnd.comb N i * t i (N-i)) (N+1)

def sweep (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => sweep p n && p n

def cell (R : Nat) (blob : Nat → Nat) (i m : Nat) := blob m / R^i % R

def bits (a : Nat) : (Fin 4 → Bool) := fun i => decide (a / (2^i.val) % 2 = 1)

def subMask (s t : Nat) := (s &&& t) == s

abbrev Source := Option (Fin 11)

def samples : Source → Nat
  | none => 1
  | some j => FastRows.radix j.val

def divider : Source → Nat
  | none => 32
  | some j => 16 * FastRows.radix j.val

def divisor (x : Source) (k d : Nat) := divider x ^ (k+d) * samples x

def mode (j : Fin 11) (c a : Nat) := if a<c then some j else none

def test0 (m : (Fin 4 → Bool)) (i : Fin 4) : Nat := if m i then 0 else 1

def packedVisit (k d R : Nat) (m : (Fin 4 → Bool)) :=
  (16*test0 m 0+8*test0 m 1+4*test0 m 2+2*test0 m 3+2*R)^k *
  (16*test0 m 0+24*test0 m 1+28*test0 m 2+30*test0 m 3+64+30*R)^d

def eraseBit (g : Nat → Nat) (b m : Nat) :=
  if m &&& b = 0 then g m - g (m+b) else g m

def visit (k d : Nat) : Nat → Nat :=
  let f := fun s => packedVisit k d (2^144) (bits s)
  eraseBit (eraseBit (eraseBit (eraseBit f 1) 2) 4) 8

/-- The finite tables are parameters to keep arithmetic independent of their large imports. -/
structure Banks where
  book : Nat → Nat → Nat → Nat
  lane : Nat → Nat

namespace Banks
variable (A : Banks)

def readExact (b k d m : Nat) :=
  let n := 144*(k+d+1)
  (A.book b k d >>> (n*m)) % 2^n

def stored (x : Source) (k d : Nat) : Nat → Nat :=
  match x with
  | none => visit k d
  | some j => A.readExact j.val k d

abbrev Page := Nat → Nat → Nat

def mulPage (W A : Page) (a : Nat) :=
  FastRows.acc (fun i => FastRows.acc (fun m => W i m*A i m) 16) (a+1)

def take (x : Source) (k d D : Nat) (V : Page) :=
  ceilQ (mulPage (cell (2^144) (A.stored x k d)) V (k+d)) (divisor x k d*D)

def maxN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (maxN f n) (f n)

def envelope (k : Nat) (P : Page) (i m : Nat) :=
  maxN (fun t => if subMask t m && (k==0 || t != 15) then P i t else 0) 16

def direct (x : Source) (k : Nat) (V : Page) : Page :=
  match x with
  | none => envelope k V
  | some _ => V

def totalPrice (x : Source) (k d D : Nat) (V : Page) :=
  A.take x k d D (direct x k V)

def cellWay (h i : Nat) := (A.lane h >>> (208*i))%2^208

def ways (h i : Nat) :=
  if h<9 then if i<78 then A.cellWay h i else FastEnd.ways h i else FastEnd.ways h i

def meter : Nat := 1020^5

def guardWord (a b : Nat) :=
  if a+b≤4 then FastEnd.bill a b * 1020^(4-(a+b)) else 0

def contribution (i l a b r : Nat) :=
  FastEnd.comb i a * FastEnd.comb l b * guardWord a b *
    (A.ways r (l-b)*FastEnd.fac (l-b))

def guard (i l r : Nat) :=
  U * FastRows.acc (fun a => FastRows.acc (fun b => A.contribution i l a b r)
    (min l (4-a)+1)) (min i 4+1)

def cardinal (m : Nat) := m%2 + ((m/2)%2 + ((m/4)%2 + (m/8)%2))

def allTop (X : Profile) (a h : Nat) :=
  maxN (fun i => maxN (fun r => X i h r) 5) (a+1)

def exactEnd (X : Profile) (D : Nat) : Profile :=
  fun N k d => A.totalPrice (mode 8 6 (k+d)) k d D (fun i m => X i (N-(k+d)) (cardinal m))

def finish (X : Profile) (D : Nat) : Profile := fun N k d =>
  if k+d<18 then A.exactEnd X D N k d else
    6^d * ceilQ (allTop X (k+d) (N-(k+d))) D

def back (m : Nat) := A.finish (fun i l r => A.guard i l (m+r)) meter

def next (Y : Profile) := A.finish Y 1

end Banks

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
