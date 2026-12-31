import RetainLanePrice2752

namespace RetainPacked2752
set_option autoImplicit false

def sample (f : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f j :: sample f (j+1) n

def triangle (f : Nat → Nat) (j : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, len => sample f j len
  | n+1, k, len =>
    let row := triangle f j n (k-1) (len+1)
    row.zipWith (fun x y => 2048*x + (if k=0 then 1 else 8)*y) row.tail

def asleep (f : Nat → Nat) (n k i : Nat) := (triangle f i n k 1).headD 0

def descend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * descend n k

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

abbrev Groups :=
  Fin 4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def rowNumerator (q extra h D j : Nat) (base : Nat → Nat) (G : Nat → Nat → Nat) :=
  add (fun a =>
    let k := h-j-a
    let n := max (q-j-(D+a)) k
    add (fun i =>
      pay (asleep base n k i)
        (G a i * (fact D * descend extra a) * 2048^(4*q-(D+a+n)))) (q+1)) (extra+1)

def feeDivisor (q : Nat) :=
  2^500 * (1024*2^32)^(2*q) * ((1020 * 32400^2)^79 * 256^0) * 2048^(4*q)

def feeCalc (q : Nat) (B : Nat → Nat → Nat) (G : Groups) : Tariff :=
  fun d m r b s p y h D =>
    let v := add (fun j =>
      rowNumerator q (q-s-p-(b-p)) h D j (B j) (G d m r b s p y D j)) (min q (s+p)+1)
    (v * (1000000*2^320) + feeDivisor q - 1) / feeDivisor q

end RetainPacked2752
