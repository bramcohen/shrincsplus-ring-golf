import Alias29Alphabet
namespace Alias29.FastRows
open Alphabet
set_option linter.unusedVariables false

def radix (b : Nat) := if b < 2 then 255 else if b < 8 then 1445 else 2025
def lookup (b : Nat) := if b = 0 then top else if b = 1 then second else if b < 8 then middle else last

def cap (b : Nat) := if b = 0 then 7 else if b = 1 then 6 else if b < 8 then 8 else 7

def R : Nat := 2^24

def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc f n + f n

def axis (stride : Nat) := acc (fun i => R^(stride*i)) 9
def shifts := axis 1 * (axis 17 * (axis 289 * (axis 4913 * 1)))

def hist (w n : Nat) := acc (fun j =>
  let a := word w j
  R^(digit a 0 + 17*digit a 1 + 289*digit a 2 + 4913*digit a 3)) n
def packed (b : Nat) := hist (lookup b) (radix b) * shifts

def bin (r f i : Nat) : Nat :=
  if i=0 then 2*f*2048 - r*2048
  else min (2*f*2048 - r*2048/2^i) (r*4096/2^i - f*2048)


def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def base : Nat := 2^136
def multi (b f : Nat) := acc (fun i => bin (radix b) f i * base^i) 12

def chunk (b z w : Nat) :=
  (packed b >>> (6936*((z-1)+17*(w-1)))) % (2^6936)
def cnt (b x y z w : Nat) :=
  if x*y*z*w = 0 then 0 else
  (chunk b z w >>> (24*((x-1)+17*(y-1)))) % R
def canon {α : Type} (n : Nat) (f : Nat → α) := match n with
  | 0 => f 0
  | n+1 => f (n+1)

def amountAt (b : Nat) (f : Nat → Nat) (x y z w : Nat) :=
  let n := cap b+1
  if x>n ∨ y>n ∨ z>n ∨ w>n then (0:Int) else ((canon (cnt b x y z w) f : Nat) : Int)
def δ (f : Nat → Int) (x : Nat) := canon x f - canon (x+1) f
def quickDiff (b : Nat) (f : Nat → Nat) (x y z w : Nat) :=
  δ (fun a => δ (fun c => δ (fun d => δ (amountAt b f a c d) w) z) y) x


def central (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then cnt b x y n n * (2 * v^0) else 0) + (
  (if n ≤ w then cnt b x y z n * (1 * v^0) else 0) + (
  cnt b x y z w * (1 * v^1) + (
  0)))))

def front00 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (0 * v^0) + (
  (if n ≤ y then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then cnt b n y z n * (2 * v^0) else 0) + (
  cnt b n y z w * (2 * v^1) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (0 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))))))))

def front02 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then cnt b n y z n * (2 * v^0) else 0) + (
  cnt b n y z w * (2 * v^1) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))))))))

def front10 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (0 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))

def front12 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))

def front20 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front22 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front30 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front32 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front40 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front42 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front (start m : Nat) := match start,m with
  | 0,0 => front00
  | 0,2 => front02
  | 1,0 => front10
  | 1,2 => front12
  | 2,0 => front20
  | 2,2 => front22
  | 3,0 => front30
  | 3,2 => front32
  | 4,0 => front40
  | 4,2 => front42
  | _,_ => fun _ _ _ _ _ _ => 0
def back00 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (0 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back02 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back10 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (0 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back12 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back20 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (0 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back22 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def back30 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (0 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def back32 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def back40 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def back42 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def back (start m : Nat) := match start,m with
  | 0,0 => back00
  | 0,2 => back02
  | 1,0 => back10
  | 1,2 => back12
  | 2,0 => back20
  | 2,2 => back22
  | 3,0 => back30
  | 3,2 => back32
  | 4,0 => back40
  | 4,2 => back42
  | _,_ => fun _ _ _ _ _ _ => 0
def mulTerm (x : Int) (y : Nat) := if x=0 then (0:Int) else x*y
def value (b s m k a c v : Nat) (f : Nat → Nat) :=
  let n := cap b+2
  total (fun x => total (fun y => total (fun z => total (fun w =>
    mulTerm (quickDiff b f x y z w)
    ((central b v x y z w)^k * (front s m b v x y z w)^a * (back s m b v x y z w)^c)) n) n) n) n
/-! Row-packed evaluation of `code`. `value` takes the fourfold difference `quickDiff` point by
point, about 15 big-number Int subtractions at each of the 10⁴ grid points. Here each row along `w`
is packed into one Nat with `rpWidth`-bit fields, the eight neighbouring rows are added, and the `w`
difference is a shift. So the differencing is a few GMP operations per row, and only Nat arithmetic
is left per point. `code_eq` in `Alias29FastValue` proves `code` equal to the `value` form. -/
def rpWidth : Nat := 1700
def rpAmount (b : Nat) (f : Nat → Nat) (x y z w : Nat) : Nat :=
  let n := cap b+1
  if x>n ∨ y>n ∨ z>n ∨ w>n then 0 else canon (cnt b x y z w) f
def rpRow (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat :=
  acc (fun w => rpAmount b f x y z w <<< (rpWidth*w)) (cap b+2)
def rpRowAt (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat :=
  canon x (fun a => canon y (fun c => canon z (fun d => rpRow b f a c d)))
def rpEven (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat :=
  rpRowAt b f x y z + rpRowAt b f (x+1) (y+1) z + rpRowAt b f (x+1) y (z+1) + rpRowAt b f x (y+1) (z+1)
def rpOdd (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat :=
  rpRowAt b f (x+1) y z + rpRowAt b f x (y+1) z + rpRowAt b f x y (z+1) + rpRowAt b f (x+1) (y+1) (z+1)
def rpPlus (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat := rpEven b f x y z + (rpOdd b f x y z >>> rpWidth)
def rpMinus (b : Nat) (f : Nat → Nat) (x y z : Nat) : Nat := rpOdd b f x y z + (rpEven b f x y z >>> rpWidth)
def rpDigit (N w : Nat) : Nat := (N >>> (rpWidth*w)) % 2^rpWidth
def rpWeight (b s m k a c v x y z w : Nat) : Nat :=
  (central b v x y z w)^k * (front s m b v x y z w)^a * (back s m b v x y z w)^c
def rpPos (b s m k a c v : Nat) (f : Nat → Nat) (x y z w : Nat) : Nat :=
  let e := rpDigit (rpPlus b f x y z) w
  let o := rpDigit (rpMinus b f x y z) w
  if e ≤ o then 0 else (e - o) * rpWeight b s m k a c v x y z w
def rpNeg (b s m k a c v : Nat) (f : Nat → Nat) (x y z w : Nat) : Nat :=
  let e := rpDigit (rpPlus b f x y z) w
  let o := rpDigit (rpMinus b f x y z) w
  if o ≤ e then 0 else (o - e) * rpWeight b s m k a c v x y z w
def rpSum (n : Nat) (g : Nat → Nat → Nat → Nat → Nat) : Nat :=
  acc (fun x => acc (fun y => acc (fun z => acc (fun w => g x y z w) n) n) n) n
def rpValue (b s m k a c v : Nat) (f : Nat → Nat) : Int :=
  (rpSum (cap b+2) (rpPos b s m k a c v f) : Int) - (rpSum (cap b+2) (rpNeg b s m k a c v f) : Int)
def code (b s m k a c : Nat) := rpValue b s m k a c (base^12) (multi b)
def linear (b s m k a c : Nat) := value b s m k a c 1 id
end Alias29.FastRows
