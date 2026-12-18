import Alias29IntegerStep
namespace Alias29.Integer
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000
def memo (f : Nat → Nat) (n : Nat) := match n with
  | 0 => f 0
  | k+1 => f (k+1)
def unfoldKey (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (v : Nat) :=
  f (v%32) (v/32%32) (v/1024%32) (v/32768%32) (v/1048576%2) (v/2097152%2) (v/4194304%2)
def uniform (u q : Nat) : Nat → Nat → Nat
  | 0 => fun k => ceil (amount k 0 (q-k) 0 false*S) (denom*2048^(q-k))
  | d+1 => fun k => broad u q (10-d) k (memo (uniform u q d))
def staged (u q : Nat) : Nat → Nat → Nat
  | 0 => unfoldKey (fun k x y z _ _ tz => terminal u q k (q-k-x-y-z) z tz)
  | d+1 => unfoldKey (fun k x y z tx ty tz =>
      step u q (10-d) k x y z tx ty tz (memo (uniform u q d)) (memo (staged u q d)))
def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => choose n k*(n-k)/(k+1)
def initial (u q k : Nat) :=
  if k≥11 then merge (uniform u q 11 k) else memo (staged u q 11) k
def run (u q r : Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*((initial u q k >>> (W*r)) % B)) (q+1)
end Alias29.Integer
