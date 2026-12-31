import Uniform2752DonorScale

namespace Uniform2752RetainedFeeWord
open Uniform2752DonorScale
set_option autoImplicit false

def advance (r a d : Nat) := a*a + (d/65536)*r*(2*a+d)

theorem exact_step (r a d : Nat) (hd : 65536 ∣ d) :
    65536 * advance r a d = 65536*a*a + d*r*(2*a+d) := by
  unfold advance
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_div_cancel' hd]

theorem stable (d : Nat) (hd : 65536 ∣ d) : 65536 ∣ d*d :=
  dvd_mul_of_dvd_left hd d

def iterate (r : Nat) : Nat → Nat × Nat
  | 0 => (0,65536)
  | n+1 =>
    let (a,d) := iterate r n
    (advance r a d,d*d)

def complete (n r : Nat) :=
  if n = 1 then r <<< 72 else
  let (a,d) := iterate r n
  roundUp ((r <<< 72)*a) d

def fee (P : Nat → Nat) (later j t : Nat) :=
  if t < j then max (P t) (P (t+1)) * (if P t = 0 then 1 else 2) * 2^72
  else if t = j then 2^88
  else if t < 36 then (later >>> (87*(t-j-1))) % 2^87
  else
    let r := (List.range (44-t)).foldl (fun a i => max a (P (t+2+i))) 0
    ((P t + P (t+1)) <<< 72) + complete (44-t) r

structure Inputs where
  dated : Nat → Nat → Bool → Nat → Nat
  later : Nat
  headers : Nat
  blocks : Nat

def read (A : Inputs) (e j : Nat) (b : Bool) : Nat × Nat × Nat :=
  let ends := [1,2,3,4,5,8,13,20,33]
  let k := min 8 (ends.idxOf e)
  let u := min 35 j
  let v := if u < 4 then false else b
  let P := A.dated (ends[k]?.getD 33) u v
  let later := A.later >>> (87*(1126*k+offset u v))
  let rates := (List.range 44).foldr (fun t a => fee P later u t + (a <<< 89)) 0
  let i := k*68 + if u < 4 then u else 2*u-4+v.toNat
  let h := A.headers >>> (106*i)
  let blocks := (List.range 9).foldl (fun a z =>
    let label := (h >>> (16+10*z)) % 1024
    a + (((A.blocks >>> (28*label)) % 2^28) <<< (28*(z+2)))) 0x3c78f1e0000000
  (blocks,rates,h%65536)

#print axioms exact_step
#print axioms stable
end Uniform2752RetainedFeeWord
