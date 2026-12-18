import Alias29ContactsPairPrimitive
namespace Alias29.PairLite
open FastRows
abbrev Matrix := Nat → Nat → Nat
def forward (stride : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x n + (forward stride x n <<< stride)
def backward (stride : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (x n <<< (stride*n)) + backward stride x n

def rows (s n : Nat) (f : Matrix) (m : Nat) :=
  backward (s*n) (fun i => backward s (f i) n) m
def sumRows (m n : Nat) (f : Matrix) :=
  acc (fun i => acc (f i) n) m
def vec (s m n : Nat) (f : Matrix) (x : Nat → Nat) :=
  rows s n f m * forward s x n
def dot (s m n : Nat) (f : Matrix) (x : Nat → Nat) (i : Nat) :=
  if sumRows m n f * acc x n < 2^s then
    (vec s m n f x >>> (s*(n*i+(n-1)))) % (2^s)
  else acc (fun j => f i j * x j) n
end Alias29.PairLite
