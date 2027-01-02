import Mathlib.Tactic.Eval
import Uniform2752InteriorBandTariffCheck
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

open Uniform2752InteriorBandTariff (polynomial parts code)
open Uniform2752InteriorBandTariffCheck (TK)

def laterRow (c : Nat) : List (List Nat × Nat) :=
  (polynomial TK 29 c).map fun term =>
    let k := term.1
    let count := ((parts k).head?.map (·.2)).getD 0
    (k.map code, term.2 * 65536^(4-k.length) * count)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
private def columns : List (List (List Nat × Nat)) := eval%
  [206, 207, 208, 209, 211, 214, 217, 220, 224, 225, 227].map laterRow

private def colIndex (t : Nat) := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 6, 7, 8, 10, 10, 9] : List Nat).getD t 0

def priceRow (c : Nat) (J : List Nat) : List (List Nat × Nat) :=
  (polynomial TK 29 c).filterMap fun term =>
    let k := term.1
    let hit := (parts k).find? fun p => p.1.map code == J
    hit.map fun p => (k.map code, term.2 * 65536^(4-k.length) * p.2)

private def choices : List (Nat × List (List Nat)) :=
  [(206, [[3, 3], [3, 3, 3], [4, 4], [6], [6, 6], [6, 6, 6], [6, 7]]),
   (207, [[3, 3, 3], [4, 4], [6], [6, 6], [6, 6, 6]]),
   (208, [[4, 4], [6], [6, 6], [6, 6, 6]]),
   (209, [[0, 6, 7], [3, 6], [4, 6], [6]]),
   (211, [[0, 6, 7], [3, 6], [4, 6], [6]]),
   (214, [[1, 6, 7], [3, 6], [4, 6], [6], [6, 6, 6]]),
   (217, [[3, 6], [3, 6, 6, 6], [6], [6, 6, 6]]),
   (220, [[3, 6], [3, 6, 6, 6], [6], [6, 6, 6]]),
   (224, [[3, 3, 6], [3, 3, 6, 7], [4, 6], [4, 6, 7], [5, 6, 7]]),
   (225, [[3, 3, 6], [3, 3, 6, 7], [4, 6], [4, 6, 7]]),
   (227, [[3, 3, 6], [3, 3, 6, 7], [4, 6], [4, 6, 7], [5, 6, 7]])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
private def marked : List (List (List Nat × List (List Nat × Nat))) := eval%
  choices.map fun p => p.2.map fun j => (j, priceRow p.1 j)

private def charges (P : Nat → Nat) (t : Nat) :=
  (List.range 8).map fun i =>
    max 32 (max (P (t+9-i)) (if i = 0 then 0 else P (t+10-i)))

private def amount (y : List Nat) (row : List (List Nat × Nat)) :=
  row.foldl (fun a term =>
    a + term.1.foldl (fun r i => r * y.getD i 0) term.2) 0

private def numerator (P : Nat → Nat) (t : Nat) (y : List Nat) :=
  (max 32 (P t) + max 32 (P (t+1))) * 2^128 + amount y (columns.getD (colIndex t) [])

def laterFee (P : Nat → Nat) (t : Nat) : Nat :=
  roundUp (numerator P t (charges P t)) (2^56)

def donorScale (P : Nat → Nat) (t : Nat) : Nat :=
  let y := charges P t
  let h := numerator P t y
  let shape : List Nat := [1,2,4,8,17,42,76,250]
  (marked.getD (colIndex t) []).foldl (fun a pair =>
    let g := pair.1.foldl (fun r i => r * (y.getD i 0 * shape.getD i 0)) 1
    let v := roundUp (amount y pair.2) g
    let d := pair.1.length
    max a (Uniform2752InteriorBandPrice.root (roundUp (v * 2^(45*d)) h) d)) 0

def donorWord (P : Nat → Nat) (fees e j : Nat) (b : Bool) : Nat :=
  if e ∉ [1,2,3,4,5,8,13,20,33] ∨ 36 ≤ j ∨ (j < 4 ∧ b = true) then 0 else
    let scales := (List.range (35-j)).foldr (fun u a =>
      donorScale P (j+1+u) + (a <<< 27)) 0
    (List.range 360).foldr (fun n acc =>
      Uniform2752DonorScale.field P fees scales j (n/10) (n%10) + (acc <<< 26)) 0

def fee (P : Nat → Nat) (j t : Nat) :=
  if t < j then max (P t) (P (t+1)) * (if P t = 0 then 1 else 2) * 2^72
  else if t = j then 2^88
  else if t < 36 then laterFee P t
  else
    let r := (List.range (44-t)).foldl (fun a i => max a (P (t+2+i))) 0
    ((P t + P (t+1)) <<< 72) + complete (44-t) r

structure Inputs where
  dated : Nat → Nat → Bool → Nat → Nat
  headers : Nat
  blocks : Nat

def read (A : Inputs) (e j : Nat) (b : Bool) : Nat × Nat × Nat :=
  let ends := [1,2,3,4,5,8,13,20,33]
  let k := min 8 (ends.idxOf e)
  let u := min 35 j
  let v := if u < 4 then false else b
  let P := A.dated (ends[k]?.getD 33) u v
  let rates := (List.range 44).foldr (fun t a => fee P u t + (a <<< 89)) 0
  let i := k*68 + if u < 4 then u else 2*u-4+v.toNat
  let h := A.headers >>> (106*i)
  let blocks := (List.range 9).foldl (fun a z =>
    let label := (h >>> (16+10*z)) % 1024
    a + (((A.blocks >>> (28*label)) % 2^28) <<< (28*(z+2)))) 0x3c78f1e0000000
  (blocks,rates,h%65536)

#print axioms priceRow
#print axioms donorScale
#print axioms donorWord
#print axioms laterRow
#print axioms laterFee
#print axioms read
#print axioms exact_step
#print axioms stable
end Uniform2752RetainedFeeWord
