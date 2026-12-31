import Mathlib.Data.Nat.Basic

namespace Uniform2752.Retain.Delete
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def radix : ℕ := 2^72

/-- Evaluate the top n factors at the digit radix. -/
def word (n g m : ℕ) : ℕ :=
  let y := min n g
  let z := min y m
  (1+4*radix)^z * (1+2*radix)^(y-z) * (1+radix)^(n-y)

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => every f k && f k

def digit (w i : ℕ) : ℕ := (w >>> (72*i)) % radix

def compare (n a w v : ℕ) : Bool :=
  every (fun i => Nat.ble (digit w i) (a * digit v i)) (n+1)

def check (n : ℕ) : Bool :=
  every (fun k => every (fun m =>
    let g := k+1
    let w := word n g m
    (if m < g then compare n 2 w (word n k m) else true) &&
    (if 0 < m ∧ m ≤ g then compare n 4 w (word n k (m-1)) else true)) 3) 28

end Uniform2752.Retain.Delete
