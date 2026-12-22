import Alias29ContactsPairGather

namespace Alias29.PairLite.Oriented

def turn (b : Nat) (d : Bool) (f : Nat → Bool → Nat) (i : Nat) (p : Bool) :=
  if i ≤ FastRows.cap b then f i (if d then p else !p)
  else if d then 0 else f i p

def axis (b : Nat) (d : Bool) (f : Nat → Bool → Nat) (p : Bool) :=
  let g := fun i => turn b d f i p
  Nat.add
    (Nat.add (Nat.add (g 0) (g 1)) (Nat.add (g 2) (Nat.add (g 3) (g 4))))
    (Nat.add (Nat.add (g 5) (g 6)) (Nat.add (g 7) (Nat.add (g 8) (g 9))))

def square (b : Nat) (d e : Bool) (f : Nat → Nat → Bool → Nat) (p : Bool) :=
  axis b d (fun x => axis b e (f x)) p

def diff (f : Bool → Nat) : Int := (f false:Int) - f true

def inner (b : Nat) (d : Mask) (f : Nat → Nat → Nat → Nat → Nat)
    (z w : Nat) (p : Bool) :=
  square b (d 0) (d 1) (fun x y q => if q then 0 else f x y z w) p

def sweep (b : Nat) (d : Mask) (f : Nat → Nat → Nat → Nat → Nat)
    (g : Nat → Nat → Nat) (p : Bool) :=
  square b (d 2) (d 3) (fun z w q => Nat.mul (inner b d f z w q) (g z w)) p

end Alias29.PairLite.Oriented

namespace Alias29.PairLite.Oriented

def powers (c : Nat) : Nat → Nat
  | 0 => 1
  | L+1 => Nat.add 1 (Nat.shiftLeft (Nat.mul c (powers c L)) 12400)

def centers (a L c : Nat) := Nat.mul (Nat.pow c a) (powers c L)

variable (u b R : Nat) (m d : Mask)
def right (z w : Nat) :=
  let s := PairLite.starts u b
  factorAt (decide (2<s)) (PairLite.offer2 b false R 0 0 z w) +
  factorAt (decide (3<s)) (PairLite.offer3 b false R 0 0 z w)

def left (x y z w : Nat) :=
  let s := PairLite.starts u b
  factorAt (decide (0<s)) (PairLite.offer0 b false R x y z w) +
  factorAt (decide (1<s)) (PairLite.offer1 b false R x y z w)

def fee (x y z w : Nat) :=
  let s := PairLite.starts u b
  PairLite.reserve (m 0) (decide (0<s)) b (PairLite.offer0 b false R x y z w) *
  (PairLite.reserve (m 1) (decide (1<s)) b (PairLite.offer1 b false R x y z w) *
  (PairLite.reserve (m 2) (decide (2<s)) b (PairLite.offer2 b false R 0 0 z w) *
   PairLite.reserve (m 3) (decide (3<s)) b (PairLite.offer3 b false R 0 0 z w)))

def cost (x y z w : Nat) :=
  let mass := FastEnd.fastMass b x y z w
  if mass=0 then 0 else Nat.mul mass (fee u b R m x y z w)

def row (a L l x y z w : Nat) :=
  let v := cost u b R m x y z w
  if v=0 then 0 else Nat.mul v (Nat.mul
    (centers a L (center b R x y z w)) (Nat.pow (left u b R x y z w) l))

def cell (a L x y : Nat) (p : Bool) :=
  let h := roleCount m true
  let l := roleCount m false
  let c := Nat.mul (fall y h) (fall x l)
  if c=0 then 0 else Nat.mul c (sweep b d
    (row u b R m a L (x-l))
    (fun z w => Nat.pow (right u b R z w) (y-h)) p)

end Alias29.PairLite.Oriented

namespace Alias29.PairLite.Oriented

def bits (i a c r : Bool) : Mask :=
  fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r

def eight (F : Bool → Bool → Bool → Nat) :=
  F true true true + F true true false + (F true false true + F true false false) +
  (F false true true + F false true false + (F false false true + F false false false))

def part (u b x y a L : Nat) (i out hit p : Bool) :=
  eight fun j k l =>
    if (i || j || k || l) = hit then
      (if hit then 1 else 4) *
        cell u b (2^496) (bits i j k l) (bits j k l out) a L x y p
    else 0

def direct (u b x y a L : Nat) (i out hit : Bool) :=
  Nat.sub (part u b x y a L i out hit false) (part u b x y a L i out hit true)

end Alias29.PairLite.Oriented
