import RetainPackedRank2752

namespace RetainPacked2752
open Alias29
set_option autoImplicit false

def bits (m : Nat) : PairLite.Mask := fun j => m.testBit j.val

def dueWord (inc : Bool) (d : Fin 4) (m : Nat) := 2 * (m % 2^d.val) + inc.toNat

def pop (m : Nat) := (m.testBit 0).toNat + (m.testBit 1).toNat +
  (m.testBit 2).toNat + (m.testBit 3).toNat

def digitAt (f : Nat → Nat) (s : Nat) :=
  let R := f 1 + 1
  f R / R^s % R

def maskDigit (u k E L l m : Nat) (v : Bool) (s : Nat) :=
  let H := fun a : Bool => if a then L else E
  if E+L ≤ 5 then
    digitAt (fun R => directCode u 7 k H v R (bits l) (bits m)) s
  else
    digitAt (fun R => PairLite.freeAt u 7 k H v R (bits l)) s

def maskWeight (u q k E L l m s : Nat) :=
  let r := pop l
  if s+(q-(k+E+L))+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2 then
    (if 0 < r then 1 else 4) * (maskDigit u k E L l m true s + maskDigit u k E L l m false s)
  else 0

end RetainPacked2752
