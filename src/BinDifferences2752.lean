import ImageStreamCodec2752
import Uniform2752InteriorBandSieveBinsTab

namespace Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsPack Uniform2752InteriorBandSievePacked

private abbrev Steps := List (Nat × List Nat)

private def positions (bytes : List Nat) : List (Nat × Nat × Steps) := Id.run do
  let mut cols : List Nat := []
  let mut steps : Steps := []
  let mut keys : List (Nat × Nat × Steps) := []
  for t in bytes.reverse do
    if t < 21 then
      cols := t :: cols
    else if t < 150 then
      steps := (t - 20, cols) :: steps
      cols := []
    else
      keys := ((t - 150) / 3, (t - 150) % 3, steps) :: keys
      steps := []
  return keys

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

private def fill (packed : Array Nat) :
    Nat → Steps → List (Nat × List (Nat × Nat))
  | _, [] => []
  | p, (d, cs) :: ds =>
    let l := p - d
    (l, cs.map fun c => (c, fieldAt 288 (packed[c]?.getD 0) l)) :: fill packed l ds

def replayRows (i n : Nat) (s : String) : Rows :=
  let keys := positions (Alias29.Streams.decode s (List.replicate n 1))
  let a := ((List.range 63).map fun j => aggN (j / 21) (j % 21)).toArray
  let w := ((List.range 129).map (wtN i)).toArray
  keys.map fun (m, e, ds) => (m, e, fill (words a w i m e) 129 ds)

end Uniform2752InteriorBandSieveBinsTab
