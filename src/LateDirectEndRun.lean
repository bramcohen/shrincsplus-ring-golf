import LateDirectBillRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

structure Ends where
  fine : Nat → State → Bool → Nat → Nat → Nat
  pool : Nat → Nat → Nat → Nat

namespace Ends

def cut (n : Nat) := if n ≤ 8 then n+1 else if n < 20 then 4 else 3

def limit (n : Nat) := max (cut n) 5

def base (T : Ends) (n f r : Nat) (j s : Nat) := T.pool f (min n (j+r)) s

def price (T : Ends) (n f : Nat) (w : State) (o : Bool) (j s : Nat) :=
  if j < cut n then T.fine f w o j s else T.base n f (w.x+w.y+w.z) j s

def maximum (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => max (maximum F t) (F t)

def peak (T : Ends) (n f r j : Nat) := maximum (T.base n f r j) (j+1)

end Ends
end Uniform2754.LateProduct.Fast.Bank.Run
