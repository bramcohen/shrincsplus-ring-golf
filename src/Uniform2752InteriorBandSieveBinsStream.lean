import Lean.ToExpr
import ImageStreamCodec2752

/-!
Lightweight stream decoder for `Uniform2752InteriorBandSieveBinsData*` row tables,
isolated from `Uniform2752InteriorBandSieveBinsPack` and its heavy lookup imports so
that `eval%` table decoding runs in minimal memory.
-/

namespace Uniform2752InteriorBandSieveBinsStream

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
end FastLit

def unpackStreamRows (metaBytes valBytes : Array Nat) :
    List (Nat × Nat × List (Nat × List (Nat × Nat))) := Id.run do
  let nRows := metaBytes.getD 0 0
  let mut mp := 1
  let mut vp := 0
  let mut rowsOut : Array (Nat × Nat × List (Nat × List (Nat × Nat))) := Array.mkEmpty nRows
  for _ in [:nRows] do
    let M := metaBytes.getD mp 0
    let eta := metaBytes.getD (mp + 1) 0
    let nGs := metaBytes.getD (mp + 2) 0
    mp := mp + 3
    let mut gsOut : Array (Nat × List (Nat × Nat)) := Array.mkEmpty nGs
    for _ in [:nGs] do
      let g := metaBytes.getD mp 0
      let nPairs := metaBytes.getD (mp + 1) 0
      mp := mp + 2
      let mut pairsOut : Array (Nat × Nat) := Array.mkEmpty nPairs
      for _ in [:nPairs] do
        let col := metaBytes.getD mp 0
        let vl := metaBytes.getD (mp + 1) 0
        mp := mp + 2
        let mut v := 0
        for j in [:vl] do
          v := v + (valBytes.getD (vp + j) 0 <<< (8 * j))
        vp := vp + vl
        pairsOut := pairsOut.push (col, v)
      gsOut := gsOut.push (g, pairsOut.toList)
    rowsOut := rowsOut.push (M, eta, gsOut.toList)
  return rowsOut.toList

end Uniform2752InteriorBandSieveBinsStream
