/- Recurrences shared by the compiled warm rows. -/
namespace WarmMini
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 150000
def coeff := 2^32
def radix := 2^1824
def via (n : Nat) (f : Nat → Nat) :=
  match n with
  | 0 => f 0
  | i+1 => f (i+1)
def unit (n _k : Nat) := if n=0 then 1 else 0
def noMore (n k : Nat) := if k=0 then unit n 0 else 0
def draw (h k v : Nat) (f : Nat → Nat) :=
  ((coeff*min h k+k-1)/k) * (v*via (k-h) f)
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def split (h k n v : Nat) (lower : Nat → Nat → Nat) : Nat → Nat
  | 0 => via n fun p => via k (lower p)
  | m+1 =>
    let i:=m+1
    split h k n v lower m + ((coeff^i+fact i-1)/fact i)*v^i*
       (via (n-i) fun p => via (k-i*h) (lower p))
abbrev Row := Nat → Nat → Nat
abbrev Draw := (Nat → Nat) → Nat → Nat
def body (code h v : Nat) (reduceRow : Draw) (lower : Row) (n : Nat) (prev : Nat → Nat) (k : Nat) :=
  if k=0 then unit n 0 else
    let op := (code >>> (2*(k-1)))%4
    if op=1 then (if n=0 then 0 else reduceRow prev k) else
    if op=2 then split h k n v lower (min n ((k+h-1)/h)) else unit n 0
def row (code h v : Nat) (reduceRow : Draw) (lower : Row) : Row
  | 0 => body code h v reduceRow lower 0 (fun _ => 0)
  | i+1 => body code h v reduceRow lower (i+1) (row code h v reduceRow lower i)
end WarmMini
