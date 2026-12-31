namespace WarmCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 50000
structure Bin where
 rows : Nat
 freq : Nat
 size : Nat
abbrev Book := Fin 16 → Bin
def coeff (x i : Nat) := (x >>> (20*i)) % (2^20)
def line (x i : Nat) := coeff x i + (coeff x (i+1) <<< 560)
def term (r f j k m t : Nat) :=
 let x := r >>> (120*j)
 ((f >>> (11*j)) % 2048) * ((line x 0)^k * (line x 2)^m * (line x 4)^t)
def total (r f k m t : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => total r f k m t j + term r f j k m t
def amount (v i : Nat) :=
 let a := (v >>> (35*i)) % (2^35)
 (a % (2^25)) <<< (a >>> 25)
def digit (x j : Nat) := (x >>> (560*j)) % (2^560)
def sign (m x : Fin 16) (j : Nat) : Int :=
 if m.val.testBit j then (if x.val.testBit j then 1 else 0)
 else (if x.val.testBit j then -1 else 1)
def orientation (m x : Fin 16) := sign m x 0 * sign m x 1 * sign m x 2 * sign m x 3
def den (rad q m t : Nat) := rad * (16*rad)^q * 4096^(m+t)
