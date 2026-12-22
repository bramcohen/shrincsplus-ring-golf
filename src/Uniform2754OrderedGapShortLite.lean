import Uniform2754OrderedGapOriented
namespace Alias29.PairLite.Short

def arg (b c i x : Nat) := if i ≤ c then x else FastRows.cap b + 1

def start (b c x y z w : Nat) :=
  center b 1 (arg b c 0 x) (arg b c 1 y) (arg b c 2 z) (arg b c 3 w)

def slot0 (b c x y z w : Nat) :=
  if 0 ≤ c then offer0 b false 1 (arg b c 0 x) (arg b c 1 y) (arg b c 2 z) (arg b c 3 w) else 0

def slot1 (b c x y z w : Nat) :=
  if 1 ≤ c then offer1 b false 1 (arg b c 0 x) (arg b c 1 y) (arg b c 2 z) (arg b c 3 w) else 0

def slot2 (b c z w : Nat) :=
  if 2 ≤ c then offer2 b false 1 0 0 (arg b c 2 z) (arg b c 3 w) else 0

def slot3 (b c z w : Nat) :=
  if 3 ≤ c then offer3 b false 1 0 0 (arg b c 2 z) (arg b c 3 w) else 0

variable (u b c : Nat) (m d : Mask)

def low (x y z w : Nat) :=
  factorAt (decide (0<starts u b)) (slot0 b c x y z w) +
  factorAt (decide (1<starts u b)) (slot1 b c x y z w)

def high (z w : Nat) :=
  factorAt (decide (2<starts u b)) (slot2 b c z w) +
  factorAt (decide (3<starts u b)) (slot3 b c z w)

def price (x y z w : Nat) :=
  reserve (m 0) (decide (0<starts u b)) b (slot0 b c x y z w) *
  (reserve (m 1) (decide (1<starts u b)) b (slot1 b c x y z w) *
  (reserve (m 2) (decide (2<starts u b)) b (slot2 b c z w) *
   reserve (m 3) (decide (3<starts u b)) b (slot3 b c z w)))

def value (k l x y z w : Nat) :=
  let v := FastEnd.fastMass b x y z w
  if v=0 then 0 else Nat.mul (Nat.mul v (price u b c m x y z w))
    (Nat.mul (Nat.pow (start b c x y z w) k) (Nat.pow (low u b c x y z w) l))

def cell (k x y : Nat) (p : Bool) :=
  let h := roleCount m true
  let l := roleCount m false
  let r := Nat.mul (fall y h) (fall x l)
  if r=0 then 0 else Nat.mul r (Oriented.sweep b d
    (value u b c m k (x-l)) (fun z w => Nat.pow (high u b c z w) (y-h)) p)

def fixed (i : Fin 4) := decide (c ≤ i.val) || d i
def fits := (!d 0 || decide (0<c)) && (!d 1 || decide (1<c)) &&
  (!d 2 || decide (2<c)) && (!d 3 || decide (3<c))

def side (k x y : Nat) (i p : Bool) :=
  Oriented.eight fun a j r =>
    let e := Oriented.bits a j r false
    if fits c e then
      (if i || a || j || r then 1 else 4) *
      cell u b c (Oriented.bits i a j r) (fixed c e) k x y p
    else 0

def total (k x y : Nat) (i : Bool) :=
  Nat.sub (side u b c k x y i false) (side u b c k x y i true)

end Alias29.PairLite.Short
