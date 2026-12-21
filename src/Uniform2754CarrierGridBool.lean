import Uniform2754CarrierGridFields

/-! The executable rank checks depend only on the sample definitions
and natural arithmetic. Keep the proof imports out of literal tables. -/
namespace Uniform2754.CarrierGrid

def mask (R m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => m + R * mask R m n

def low (b m n x : Nat) : Bool := x &&& mask (2^b) m n == x

def compareScaled (b n a c mx my x y : Nat) : Bool :=
  low (b+1) mx n x && low (b+1) my n y &&
  decide (a*x ≤ c*y) && low (b+1) (2^b-1) n (c*y-a*x)

def superSum (v : Nat → Nat) (s : Nat) :=
  ((List.range 16).map fun i => if s &&& i = s then v i else 0).sum

def check (b k d a c mx my : Nat) (p : Nat → Runs Point) (u y : Nat → Nat) : Bool :=
  (List.range 16).all fun s =>
    decide (weighted (evaluate k d 1) (p s) < 2^(b+1)) &&
    (weighted (evaluate k d (2^(b+1))) (p s) == superSum u s) &&
    compareScaled b (k+d+1) a c mx my (u s) (y s)

end Uniform2754.CarrierGrid
