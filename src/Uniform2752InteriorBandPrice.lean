import Uniform2752InteriorBandValue

/-!
The cover price of one ordinary slot.

This mirrors `price` and `unpack_max` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py
and `root` in docs/reduction/scripts/Uniform2754WorkerThreeEarlyPrices.py. The
tariff of a load and coverage (`tariff` in the Fold, from `X.expansion`) is an
input: the fee terms and the four packed root columns.
-/

namespace Uniform2752InteriorBandPrice
open Uniform2752InteriorBandValue

/-- One fee term: the indices multiplied, the index raised to the power, the
power, and the multiplicity. -/
abbrev Fee := (List Nat × Nat × Nat) × Nat

/-- A packed root column: the number of lanes, the lane width, and the
monomials (indices into the four column prices) with their packed counts. -/
structure Column where
  count : Nat
  shift : Nat
  pairs : List (List Nat × Nat)

structure Tariff where
  fees : List Fee
  columns : List Column

/-- Constants: `ALPHA`, `PRICES`, `WEIGHT`, `UNIT`, `COMMON = lcm SHAPE`,
`SHAPE` and `COST`. -/
structure Consts where
  alpha : Nat
  prices : Nat
  weight : Nat
  unit : Nat
  common : Nat
  shape : List Nat
  cost : Nat

def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- Binary search for the least `hi` with `hi ^ k ≥ n` between `lo` and `hi`. -/
def rootAux (n k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if n ≤ mid ^ k then rootAux n k f lo mid else rootAux n k f mid hi
    else hi

/-- `root`: the least `r ≤ 2^⌈bits/k⌉` with `r^k ≥ n`, by the Python's binary
search (so `root 0 k = 1`). -/
def root (n k : Nat) : Nat :=
  let m := cdiv (bitLength n) k
  rootAux n k (m + 1) 0 (2 ^ m)

def prodAt (x : List Nat) (key : List Nat) : Nat := key.foldl (fun p t => p * x.getD t 0) 1

/-- `unpack_max`: the largest lane of the packed column at the prices `x`. -/
def unpackMax (C : Column) (x : List Nat) : Nat :=
  let s := C.pairs.foldl (fun s p => s + p.2 * prodAt x p.1) 0
  (List.range C.count).foldl (fun m i => max m ((s >>> (C.shift * i)) % 2 ^ C.shift)) 0

def maxList (l : List Nat) : Nat := l.foldl max 0

/-- `price`: the donor allowances and the fee of a slot with site prices `y`
(two donor sites, then the eight shapes). -/
def price (K : Consts) (T : Tariff) (y : List Nat) : List Nat × Nat :=
  let v := y.drop 2
  let x := [maxList (v.take 4), maxList ((v.drop 4).take 2), v.getD 6 0, v.getD 7 0]
  let h0 := T.fees.foldl
    (fun s f => s + f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2) 0
  let h := cdiv h0 12 + (y.getD 0 0 + y.getD 1 0) * K.weight * K.unit ^ 3
  let scale := maxList ((T.columns.zipIdx).map fun p =>
    let r := p.2 + 1
    root (cdiv (unpackMax p.1 x * (K.alpha * K.prices) ^ r) (h * K.common ^ r)) r)
  let donors := (y.take 2).map (fun u => cdiv (u * K.alpha * K.weight * K.unit ^ 3) h) ++
    (K.shape.zip v).map (fun p => cdiv (p.1 * p.2 * scale) K.prices)
  (donors, cdiv (h * K.cost) (K.weight * K.unit ^ 4))

end Uniform2752InteriorBandPrice
