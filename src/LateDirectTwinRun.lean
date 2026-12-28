import LateDirectSlice

namespace Uniform2754.LateProduct.Fast.Bank.Run

def digit (Z bits t : Nat) := (Z >>> (bits*t)) &&& (2^bits-1)

def times (x y : Nat) := if Nat.beq x 0 then 0 else Nat.mul x y

def low (D A n k m bits Z : Nat) (P : Nat → Nat → Nat) :=
  total (fun d => arg d fun t =>
    (D^(n-t) * A^(n-(k+t))) *
      total (fun e => times (digit Z bits (m*t+e)) (P t e)) (t+1)) (min (n+1) m)

def budget (D A n bits B : Nat) :=
  (n+1) * (D^n * A^n * ((n+1) * (2^bits * B)))

end Uniform2754.LateProduct.Fast.Bank.Run
