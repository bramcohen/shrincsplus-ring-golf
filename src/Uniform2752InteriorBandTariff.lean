import Uniform2752InteriorBandPrice

/-!
The tariff of a load and coverage: the fee terms and the packed root columns
that `Uniform2752InteriorBandPrice.price` evaluates.

This mirrors `tariff`, `covers` and `pack` in
docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py, and `available`,
`onto`, `small`, `possible`, `choose`, `polynomial`, `parts` and `expansion` in
docs/reduction/scripts/Uniform2754WorkerThreeEarlyPrices.py, with the site
weights `weights` of docs/reduction/scripts/Uniform2754WorkerThreeEarlyRates.py.

Two differences of form, neither seen by `price`: the fee terms are listed one
per row entry instead of summed by key (the fee is linear in them), and the
transforms are grouped by sorting instead of in insertion order (each root
column keeps the maximal rows, which do not depend on the order, and `price`
takes the largest lane).

Weights are powers of two, `w = 2^code`; tuples of weights are nondecreasing
lists.
-/

namespace Uniform2752InteriorBandTariff
open Uniform2752InteriorBandValue Uniform2752InteriorBandPrice

/-- Constants: `WEIGHT`, `UNIT`, `B`, `COMMON`, `SHAPE`, `GROUPS`. -/
structure Consts where
  weight : Nat
  unit : Nat
  b : Nat
  common : Nat
  shape : List Nat
  groups : List Nat

/-- The site weights of `EarlyRates.weights`, one per site class. -/
def siteWeights : List Nat :=
  (List.range 8).flatMap fun i =>
    (List.range (2 ^ i + 1)).map fun x => if x = 0 ∨ x = 2 ^ i then 2 ^ (7 - i) else 2 ^ (8 - i)

/-- `W[w]`: the number of sites of weight `w`. -/
def W (w : Nat) : Nat := [(1, 2), (2, 129), (4, 65), (8, 33), (16, 17), (32, 9), (64, 5), (128, 3)]
  |>.lookup w |>.getD 0

theorem W_eq : [1, 2, 4, 8, 16, 32, 64, 128].all (fun w => W w == siteWeights.count w) = true := by
  decide +kernel

def available (w r : Nat) : Nat := if w = r ∨ w = 1 then W w else W w - (r / w - 1)

/-- `comb n k`, zero for `k > n`. -/
def binom (n k : Nat) : Nat :=
  ((List.range k).foldl (fun (acc : Nat × Nat) i => (acc.1 * (n - i) / (i + 1), 0)) (1, 0)).1

/-- The runs `(w, n)` of a nondecreasing list. -/
def runs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match runs xs with
    | (y, n) :: rest => if x = y then (y, n + 1) :: rest else (x, 1) :: (y, n) :: rest
    | [] => [(x, 1)]

/-- `combinations_with_replacement(types, k)` in its order; `fuel` bounds the
recursion (`types.length + k + 1` suffices). -/
def cwrAux : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, [], _ + 1 => []
  | f + 1, t :: ts, k + 1 => (cwrAux f (t :: ts) k).map (t :: ·) ++ cwrAux f ts (k + 1)

def cwr (ts : List Nat) (k : Nat) : List (List Nat) := cwrAux (ts.length + k + 1) ts k

/-- `onto`: the weight of the length-`d` words using each site of `J` at least
once, by inclusion and exclusion. -/
def onto (J : List Nat) (d : Nat) : Int :=
  (List.range (2 ^ J.length)).foldl
    (fun s a =>
      let sub := (J.zipIdx).foldl (fun t p => if a.testBit p.2 then t + p.1 else t) 0
      let sign : Int := if (J.length - (List.range J.length).countP a.testBit) % 2 = 0 then 1 else -1
      s + sign * (sub : Int) ^ d)
    0

def small (d : Nat) : List (List Nat × Nat) :=
  if d = 0 then [([], 1)]
  else (List.range d).flatMap fun k =>
    ((cwr [1, 2, 4, 8, 16, 32] (k + 1)).filter fun J => (runs J).all fun p => p.2 ≤ W p.1).map
      fun J => (J, (onto J d).toNat)

def possible (J : List Nat) (top : Nat) : Nat :=
  let r := if top = 0 then max 1 (J.foldl max 0) else top
  (runs J).foldl (fun p wn => p * binom (available wn.1 r) wn.2) 1

/-- `choose`: the first degree `d ≤ limit` of least score
`Σ v · possible · (q+15)^|J| · B^(d-|J|) / (B c)^d`. -/
def choose (K : Consts) (q c top limit : Nat) : Nat :=
  let num := fun d => (small d).foldl
    (fun s Jv => s + Jv.2 * possible Jv.1 top * (q + 15) ^ Jv.1.length * K.b ^ (d - Jv.1.length)) 0
  ((List.range limit).foldl
    (fun (best : Nat × Nat × Nat) i =>
      let d := i + 1
      let n := num d
      let den := (K.b * c) ^ d
      -- n / den < best.2.1 / best.2.2
      if n * best.2.2 < best.2.1 * den then (d, n, den) else best)
    (0, num 0, 1)).1

def merge {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys => if le x y then x :: merge le f xs (y :: ys) else y :: merge le f (x :: xs) ys

def halve {α : Type} : List α → List α × List α
  | x :: y :: rest => let p := halve rest; (x :: p.1, y :: p.2)
  | xs => (xs, [])

/-- A stable merge sort; `fuel` bounds the depth. -/
def msort {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | f + 1, xs =>
    match xs with
    | [] => []
    | [x] => [x]
    | _ => let p := halve xs; merge le (xs.length) (msort le f p.1) (msort le f p.2)

/-- A key for a multiset of codes `0..7` with counts below 5. -/
def keyOf (j : List Nat) : Nat := j.foldl (fun s c => s + 5 ^ c) 0

/-- The code of a weight: its base-two logarithm. -/
def code (w : Nat) : Nat := Nat.log2 w

abbrev Terms := List (List Nat × Nat)

/-- `terms[k] = v`, recorded newest first; `resolve` keeps the newest value of
each key. -/
def tset (T : Terms) (k : List Nat) (v : Nat) : Terms := (k, v) :: T

/-- The final terms: for each key its newest value. The order of the keys is
not the Python's; `price` does not depend on it. -/
def resolve (T : Terms) : Terms :=
  let sorted := msort (fun x y => decide (keyOf (x.1.map code) ≤ keyOf (y.1.map code))) 20 T
  (sorted.foldr
    (fun kv (acc : Terms × Option Nat) =>
      -- foldr visits the sorted list from the end: keep the first of each key run
      let key := keyOf (kv.1.map code)
      match acc.2 with
      | some k' => if k' = key then ((kv :: acc.1.drop 1), some key) else (kv :: acc.1, some key)
      | none => (kv :: acc.1, some key))
    ([], none)).1

def leaf (K : Consts) (q : Nat) (T : Terms) (Ks : List Nat) (left : Nat) : Terms :=
  let d := choose K q left (Ks.foldl max 0) (4 - Ks.length)
  (small d).foldl (fun T Ja => tset T (Ja.1 ++ Ks) (min K.weight (cdiv (Ja.2 * K.weight) (left ^ d)))) T

/-- `split` with the weight halving from `w`; `fuel` bounds the levels. -/
def split (K : Consts) (q : Nat) : Nat → Terms → List Nat → Nat → Nat → Terms
  | 0, T, _, _, _ => T
  | f + 1, T, Ks, left, w =>
    if left = 0 ∨ Ks.length = 4 then tset T Ks K.weight
    else if w < 64 then leaf K q T Ks left
    else
      ((List.range (1 + min (W w) (4 - Ks.length))).foldl
        (fun (acc : Terms × Bool) n =>
          if acc.2 then acc
          else (split K q f acc.1 (List.replicate n w ++ Ks) (left - n * w) (w / 2), left ≤ n * w))
        (T, false)).1

def polynomial (K : Consts) (q c : Nat) : Terms := resolve (split K q 3 [] [] c 128)

/-- `itertools.product` of `range(v + 1)` over the counts, first slowest. -/
def takes : List Nat → List (List Nat)
  | [] => [[]]
  | v :: vs => (List.range (v + 1)).flatMap fun h => (takes vs).map (h :: ·)

/-- `parts`: the sub-multisets of `k` and their counts. -/
def parts (k : List Nat) : List (List Nat × Nat) :=
  let rs := runs k
  let top := k.foldl max 0
  (takes (rs.map (·.2))).map fun hs =>
    let J := (rs.zip hs).flatMap fun p => List.replicate p.2 p.1.1
    let n := (rs.zip hs).foldl (fun s p => s * binom (available p.1.1 top - p.2) (p.1.2 - p.2)) 1
    (J, n)

/-- Remove one occurrence of each element of `j` from `k`. -/
def removeAll (k j : List Nat) : List Nat := j.foldl (fun r x => r.erase x) k

/-- One transform entry: the key of the fixed part, its code tuple, the group
tuple of the rest, and the weight. -/
abbrev Item := Nat × List Nat × List Nat × Nat

/-- Runs of equal keys after sorting. -/
def groupItems : List Item → List (List Item)
  | [] => []
  | x :: xs =>
    match groupItems xs with
    | (y :: ys) :: rest => if x.1 = y.1 then (x :: y :: ys) :: rest else [x] :: (y :: ys) :: rest
    | _ => [[x]]

abbrev Row := List (List Nat × Nat)

def radd (r : Row) (k : List Nat) (v : Nat) : Row :=
  if r.any (·.1 == k) then r.map (fun p => if p.1 == k then (k, p.2 + v) else p) else r ++ [(k, v)]

def rget (r : Row) (k : List Nat) : Nat := (r.lookup k).getD 0

def covers (v w : Row) : Bool := w.all fun kn => kn.2 ≤ rget v kn.1

/-- Keep the maximal rows: add `p` unless an earlier row covers it, and drop
the earlier rows that `p` covers. -/
def keep (rows : List Row) (p : Row) : List Row :=
  if rows.any (fun v => covers v p) then rows else rows.filter (fun v => !covers p v) ++ [p]

/-- `pack`: the lanes of a root column. -/
def pack (K : Consts) (lines : List Row) : Column :=
  let keys := lines.foldl (fun ks r => r.foldl (fun ks kn => if ks.contains kn.1 then ks else ks ++ [kn.1]) ks) []
  let bound := lines.foldl (fun m r => max m (r.foldl (fun s kn => s + kn.2 * K.unit ^ kn.1.length) 0)) 0
  let shift := bitLength bound
  ⟨lines.length, shift, keys.map fun k =>
    (k, (lines.zipIdx).foldl (fun s ri => s + (rget ri.1 k <<< (ri.2 * shift))) 0)⟩

/-- `tariff`: the fee terms and the four packed root columns. -/
def tariff (K : Consts) (q c : Nat) : Tariff :=
  let T := polynomial K q c
  let codes := T.map fun kv => kv.1.map code
  let rows := T.map fun kv => (kv.1, kv.2 * K.unit ^ (4 - kv.1.length))
  -- The row of `()`: `parts` gives `(J = [], n)` first for every term.
  let fees := (codes.zip rows).flatMap fun cr =>
    let n := ((parts cr.2.1).head?.map (·.2)).getD 0
    let a := cr.2.2 * n
    let top := cr.1.filter (6 ≤ ·)
    let sm := cr.1.filter (· < 6)
    if sm.isEmpty then [((top, 0, 0), 12 * a)]
    else sm.map fun w => ((top, w, sm.length), a * (12 / sm.length))
  let items : List Item := (codes.zip rows).flatMap fun cr =>
    ((parts cr.2.1).drop 1).map fun jn =>
      let j := jn.1.map code
      let scale := j.foldl (fun s x => s * (K.common / K.shape.getD x 1)) 1
      (keyOf j, j, (removeAll cr.1 j).map (fun x => K.groups.getD x 0), scale * cr.2.2 * jn.2)
  let sorted := msort (fun x y => decide (x.1 ≤ y.1)) 20 items
  let ps := (groupItems sorted).map fun g =>
    (((g.head?.map (·.2.1.length)).getD 0), g.foldl (fun r it => radd r it.2.2.1 it.2.2.2) [])
  let groups := (List.range 4).map fun i =>
    (ps.filter (·.1 == i + 1)).foldl (fun rows p => keep rows p.2) []
  ⟨fees, groups.map (pack K)⟩

end Uniform2752InteriorBandTariff
