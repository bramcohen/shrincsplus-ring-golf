import Mathlib.Tactic.Eval
import Uniform2752InteriorBandSieveBinsTab

namespace Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsPack Uniform2752InteriorBandSievePacked

private def words (a w : Array Nat) (i m e : Nat) : Array Nat := Id.run do
  if m < i then return #[]
  let mut total := 0
  for c in [:21] do
    total := total + sliceN 72 a[21*e+c]! (129*m) 129
  let mut modulus := 0
  for g in [:129] do
    if !(m == 3 && g == 0) && fieldAt 72 total g != 0 then
      modulus := 2 ^ (288 * (g+1))
  if modulus == 0 then return #[]
  let mut result := #[]
  for c in [:21] do
    let r := sliceN 72 a[21*e+c]! (129*(m-i)) 129
    let mut v := 0
    if r != 0 then
      for g in [i:129] do
        v := v + fieldAt 72 r g * w[g]!
    result := result.push (v % modulus)
  return result

private def levels (packed : Array Nat) : List (Nat × List (Nat × Nat)) := Id.run do
  if packed.isEmpty then return []
  let mut buckets : Array (List (Nat × Nat)) := Array.replicate 129 []
  for j in [:packed.size] do
    let c := packed.size - 1 - j
    let mut q := packed[c]!
    for l in [:129] do
      if q == 0 then break
      let v := q % (2^288)
      if v != 0 then
        let xs := buckets[l]!
        buckets := buckets.set! l ((c,v) :: xs)
      q := q >>> 288
  let mut result := []
  for l in [:129] do
    let xs := buckets[l]!
    if !xs.isEmpty then result := (l,xs) :: result
  return result

def sortedRows (i : Nat) : Rows := Id.run do
  let a := ((List.range 63).map fun j => aggN (j / 21) (j % 21)).toArray
  let w := ((List.range 129).map (wtN i)).toArray
  let mut rows : Rows := []
  for m in [i:34] do
    for e in [:3] do
      let ls := levels (words a w i m e)
      if !ls.isEmpty then rows := (m,e,ls) :: rows
  return rows.reverse

end Uniform2752InteriorBandSieveBinsTab
