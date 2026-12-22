import Alias29ContactsPairPrimitive
import Uniform2754OrderedGapOriented

-- Uniform2754OrderedGapDiagonal
namespace Alias29.PairLite.Oriented

def roles (m : Mask) := roleCount m true + roleCount m false
def width (m : Mask) (t : Nat) := 528 * (t + roles m) + 28

def mixed (u b : Nat) (m : Mask) (t B x y z w : Nat) :=
  let v := cost u b (2^496) m x y z w
  if v=0 then 0 else Nat.mul v (Nat.pow
    (Nat.add (center b (2^496) x y z w) (Nat.mul B (left u b (2^496) x y z w))) t)

def digit (v bits j : Nat) :=
  Nat.land (Nat.shiftRight v (Nat.mul bits j)) (Nat.sub (Nat.shiftLeft 1 bits) 1)

def diagonal (u b : Nat) (m d : Mask) (t z w : Nat) (p : Bool) :=
  inner b d (mixed u b m t (Nat.shiftLeft 1 (width m t))) z w p

def read (u b : Nat) (m d : Mask) (k l z w : Nat) (p : Bool) :=
  let t := k+l
  Nat.div (digit (diagonal u b m d t z w p) (width m t) l) (choose t l)

end Alias29.PairLite.Oriented

-- Uniform2754OrderedGapPoint
namespace Alias29.PairLite.Oriented

def point (u b : Nat) (m d : Mask) (k x y : Nat) (p : Bool) :=
  let h := roleCount m true
  let l := roleCount m false
  let c := Nat.mul (fall y h) (fall x l)
  if c=0 then 0 else Nat.mul c (square b (d 2) (d 3)
    (fun z w q => Nat.mul (read u b m d k (x-l) z w q)
      (Nat.pow (right u b (2^496) z w) (y-h))) p)

def half (u b k x y : Nat) (i out hit p : Bool) :=
  eight fun j s l =>
    if (i || j || s || l) = hit then
      (if hit then 1 else 4) *
        point u b (bits i j s l) (bits j s l out) k x y p
    else 0

def channel (u b k x y : Nat) (i out hit : Bool) :=
  Nat.sub (half u b k x y i out hit false) (half u b k x y i out hit true)

def full (u b k x y : Nat) (i out hit : Bool) (s : Nat) :=
  if s ≤ k+x+y then digit (channel u b k x y i out hit) 496 s else 0

end Alias29.PairLite.Oriented
