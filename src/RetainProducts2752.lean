import RetainFeeNumerator2752
import WarmDigits2752Defs

namespace RetainPacked2752.Products
set_option autoImplicit false
set_option exponentiation.threshold 65536

def stride (f g : Nat → Nat) (m n : Nat) :=
  ((add f m + 1) * (add g n + 1)).log2 + 1

def word (b : Nat) (f : Nat → Nat) (m : Nat) :=
  add (fun i => f i * 2^(b*i)) m

def product (f g : Nat → Nat) (m n : Nat) :=
  let b := stride f g m n
  WarmDigits2752.digit (word b f m * word b g n) b

def corr (d L : Nat) (f g : Nat → Nat) :=
  let p := product (fun i => f (d-i)) g (d+1) (d+L+1)
  fun z => p (d+z)

def scale (L j : Nat) := fact L / fact j

def bin (L : Nat) (w : Nat → Nat) :=
  let p := product (fun j => scale L j * w j) (scale L) (L+1) (L+1)
  fun n => p n / (fact L * scale L n)

def dots (L : Nat) (Q : Nat → Nat) :=
  let r := bin L (fun i => 2048^i * Q (L-i))
  bin L (fun j => 7^j * r (L-j))

end RetainPacked2752.Products
