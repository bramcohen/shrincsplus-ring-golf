import RetainProducts2752

namespace RetainPacked2752.Products
set_option autoImplicit false
set_option exponentiation.threshold 65536

def liftPoly (f : Nat → Nat) : Nat → Nat → Nat
  | 0, y => f y
  | n+1, 0 => 2048 * liftPoly f n 0
  | n+1, y+1 => 2048 * liftPoly f n (y+1) + 8 * liftPoly f n y

abbrev Tickets := Nat → Nat → Nat → Nat
abbrev Prices := Nat → Nat → Nat

def front (D a : Nat) (B : Tickets) (v y : Nat) :=
  add (fun i => descend a i * liftPoly (padTicket D B v i) (a-i) y) (a+1)
where
  padTicket (D : Nat) (B : Tickets) (v i y : Nat) :=
    if y ≤ D+i then B v i y else 0

def rear (on : Nat) (P T : Prices) (v x : Nat) :=
  add (fun j => P v j * 2048^j * asleep (T j) (on-j) (on-j) x) (on+1)

def column (D a on L masks : Nat) (B : Tickets) (P T : Prices) (z : Nat) :=
  add (fun v => corr (D+a) L (front D a B v) (rear on P T v) z) masks

def tariffNum (D a on L masks : Nat) (B : Tickets) (P T : Prices) :=
  dots L (column D a on L masks B P T)

def tariffCeil (q D n : Nat) :=
  let divisor := 2^(500+95*q) * (1020*32400^2)^79
  (1000000*2^320 * fact D * n + divisor - 1) / divisor

end RetainPacked2752.Products
