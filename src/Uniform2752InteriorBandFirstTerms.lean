/-!
The first-date mixing rows of a block, from the sieve rows of the band.

This mirrors `first_terms` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py,
`mix` in docs/reduction/scripts/Uniform2754WorkerThreeInterior.py,
`mix` in docs/reduction/scripts/Uniform2754WorkerThreeEarlyBlocks.py (at `j = 0`)
and `Front.rate` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorPrices.py.
The sieve rows `S.upper(q, r, first, triple)` of the band are an input, listed
by `r`.
-/

namespace Uniform2752InteriorBandFirstTerms

/-- The front coefficient of a flag. -/
structure Front where
  early : Nat
  late : Nat

/-- `Front.rate`: `max(0, early - c, late - max(0, c - limit))`. -/
def Front.rate (F : Front) (c limit : Nat) : Nat :=
  max (F.early - c) (F.late - (c - limit))

/-- `W.mix` at `j = 0`, flattened as `J.mix` returns it: the no-change weight,
then the free weights at offsets 1 to 6, then the arrival weights at offsets
1 to 6. `none` for rows longer than 7, where the Python shift would be
negative. -/
def wmix (v : List Nat) : Option (List Nat) :=
  match v with
  | [] => none
  | v0 :: rest =>
    if rest.length ≤ 6 then
      let amounts := rest.zipIdx
      let default := v0 * 2 ^ 7 + amounts.foldl (fun s p => s + p.1 * 2 ^ (5 - p.2)) 0
      let free := (List.range 6).map fun i =>
        amounts.foldl (fun s p => if i ≤ p.2 then s + p.1 * 2 ^ (6 - i) else s) 0
      let arrivals := (List.range 6).map fun i => (rest.getD i 0) * 2 ^ (5 - i)
      some (default :: free ++ arrivals)
    else none

/-- The sieve row at `r`. -/
def upper (rows : List (Nat × List Nat)) (r : Nat) : Option (List Nat) :=
  (rows.find? (fun p => p.1 == r)).map (·.2)

/-- `J.mix` at the rate of entering count `c`. -/
def mixAt (rows : List (Nat × List Nat)) (F : Front) (cap c : Nat) : Option (List Nat) :=
  (upper rows (F.rate c cap)).bind wmix

/-- The elementwise maximum of two rows. -/
def vmax : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => max x y :: vmax xs ys
  | [], ys => ys
  | xs, [] => xs

/-- `first_terms`: the mixing rows for entering counts below `k`, and when
`k ≤ before` one more row, the maximum over the counts `k` to `before`. -/
def firstTerms (rows : List (Nat × List Nat)) (F : Front) (cap k before : Nat) :
    Option (List (List Nat)) := do
  let v ← (List.range k).mapM (mixAt rows F cap)
  if k ≤ before then
    let w ← (List.range (before + 1 - k)).mapM fun i => mixAt rows F cap (k + i)
    match w with
    | [] => pure v
    | x :: xs => pure (v ++ [xs.foldl vmax x])
  else pure v

end Uniform2752InteriorBandFirstTerms
