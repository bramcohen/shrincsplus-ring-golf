namespace WarmCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 50000

structure Bin where
  rows : Nat
  freq : Nat
  size : Nat

abbrev Book := Fin 16 → Bin

def coeff (x i : Nat) := (x >>> (20*i)) % (2^20)
def line (x i : Nat) := coeff x i + (coeff x (i+1) <<< 560)
def term (r f j k m t : Nat) :=
  let x := r >>> (120*j)
  ((f >>> (11*j)) % 2048) * ((line x 0)^k * (line x 2)^m * (line x 4)^t)
def total (r f k m t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total r f k m t j + term r f j k m t
def amount (v i : Nat) :=
  let a := (v >>> (35*i)) % (2^35)
  (a % (2^25)) <<< (a >>> 25)
def digit (x j : Nat) := (x >>> (560*j)) % (2^560)
def covers (v i d p n j : Nat) : Bool :=
  decide ((digit p j - digit n j) <<< 500 ≤ amount v i * d)
def both (v off d q p n r s : Nat) : Nat → Bool
  | 0 => true
  | j+1 => covers v (off+2*j) d p n j &&
    (j == q || covers v (off+2*j+1) (2*d) (r+n) (s+p) j) &&
    both v off d q p n r s j
def one (v off d p n : Nat) : Nat → Bool
  | 0 => true
  | j+1 => covers v (off+j) d p n j && one v off d p n j
def sign (m x : Fin 16) (j : Nat) : Int :=
  if m.val.testBit j then (if x.val.testBit j then 1 else 0)
  else (if x.val.testBit j then -1 else 1)
def orientation (m x : Fin 16) := sign m x 0 * sign m x 1 * sign m x 2 * sign m x 3
def mass (a : Book) (k m t : Nat) (i : Fin 16) (z : Int) :=
  ((List.finRange 16).map (fun j =>
    if orientation i j = z then total (a j).rows (a j).freq k m t (a j).size else 0)).sum
def den (rad q m t : Nat) := rad * (16*rad)^q * 4096^(m+t)
def checkAt (a b : Book) (v rad q k m t : Nat) (i : Fin 16) :=
  both v (2*i.val*(q+1)) (den rad q m t) q
    (mass a k m t i 1) (mass a k m t i (-1))
    (mass b k m t i 1) (mass b k m t i (-1)) (q+1)
def finalAt (a : Book) (v rad q k m t : Nat) (i : Fin 16) :=
  one v (i.val*(q+1)) (den rad q m t)
    (mass a k m t i 1) (mass a k m t i (-1)) (q+1)
def check (a b : Book) (v q k m t : Nat) :=
  (List.finRange 16).all (checkAt a b v 1445 q k m t)
def last (a : Book) (v q k m t : Nat) :=
  (List.finRange 16).all (finalAt a v 2025 q k m t)
def init (a b : Book) (v q k m t : Nat) :=
  checkAt a b v 255 q k m t 0
