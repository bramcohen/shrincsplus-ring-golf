import Uniform2752InteriorBandMatrix

/-!
The core and tail rows of a block matrix.

This mirrors `core` and `tail` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py
with `weights` from docs/reduction/scripts/Uniform2754WorkerThreeInteriorWords.py.
`tail` is computed here in full. `core` takes the packed word-law tables
(`masks` in the Python, one per forced day) as input; they depend on the book
and the support, not on the band.

A forced day `d` is encoded as `d + 1`, so `0` stands for the Python's `-1`
(no forced day).
-/

namespace Uniform2752InteriorBandCore
open Uniform2752InteriorBandValue Uniform2752InteriorBandMatrix

/-- Constants: arrivals per block, `lcm(1..arrivals)`, the weight denominator
`R.DEN`, the arrival width `u`, the field width, the number of small arrival
counts, the exit ratio, `MASS` and the block width `b`. -/
structure Consts where
  arrivals : Nat
  order : Nat
  den : Nat
  u : Nat
  field : Nat
  small : Nat
  ratio : Nat
  mass : Nat
  b : Nat

/-- One weight: forced day (encoded), law index, multiplier. -/
abbrev Weight := Nat × Nat × Nat

/-- `weights`: for each number of extra arrivals, the weighted law entries.
With a forced day only that day's law is used; otherwise one arrival of the
symmetric sum is singled out by its day. -/
def weights (K : Consts) (sites : List Nat) (c force : Nat) : List (List Weight) :=
  let p := sites.foldl max 0
  if force ≠ 0 then
    ((List.range K.arrivals).foldl
      (fun (acc : List (List Weight) × Nat) m =>
        (acc.1 ++ [[(force, m, acc.2 * (K.den / K.u ^ m))]], acc.2 * (p - (c + m) * K.u)))
      ([], 1)).1
  else
    ((List.range K.arrivals).foldl
      (fun (acc : List (List Weight) × Nat) i =>
        let m := i + 1
        let scale := acc.2 * (K.order / m) * K.u ^ (K.arrivals - m)
        (acc.1 ++ [(sites.zipIdx.filter (fun s => c * K.u < s.1)).map
            fun s => (s.2 + 1, m - 1, (s.1 - c * K.u) * scale)],
         acc.2 * (p - (c + m) * K.u)))
      ([[(0, 0, K.den)]], 1)).1

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- A packed word-law table: `[c][m][h]` holds the packed fields and their sum. -/
abbrev MaskTab := List (List (List (Nat × Nat)))

def MaskTab.get (T : MaskTab) (c h m : Nat) : Nat × Nat :=
  ((T.getD c []).getD m []).getD h (0, 0)

/-- Word profiles of a book: for each of the 16 bitsets, the profiles (five
pairs, for the entering center and the four arrival days) with multiplicity. -/
abbrev Profiles := List (List (List (Nat × Nat) × Nat))

/-- `W.pack`: Möbius inversion over the four mask bits; `none` if an entry
would be negative. -/
def pack (v : List Nat) : Option (List Nat) :=
  [1, 2, 4, 8].foldlM
    (fun z bit =>
      let z' := z.zipIdx.map fun p =>
        if p.2 &&& bit = 0 then (p.1, z.getD (p.2 ||| bit) 0) else (p.1, 0)
      if z'.all (fun p => p.2 ≤ p.1) then some (z'.map fun p => p.1 - p.2) else none)
    v

/-- The inputs of `masks`: the book's word count `n`, its entering limit `k`
and exit count `after`, the support bits, the forced day (encoded), the law
scale `LAW`. -/
structure MaskIn where
  n : Nat
  k : Nat
  after : Nat
  support : Nat
  force : Nat
  law : Nat

/-- The products `a · arrive^m` for `m < n`, each but the first reduced modulo
the width. -/
def gridRow (width arrive : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, a => a :: gridRow width arrive n (a * arrive % width)

/-- The grid of one profile, flattened with index `c · count + m`:
`start · enter^c · arrive^m` for `c < k` and `m < count`, each product but the
first reduced modulo the width. -/
def gridAll (count width enter arrive : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s => gridRow width arrive count s ++ gridAll count width enter arrive k (s * enter % width)

def vadd : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: vadd xs ys
  | [], ys => ys
  | xs, [] => xs

/-- `masks`: the packed word-law table of a book for one support and forced
day, or `none` if the Python's assertions fail. -/
def masks (K : Consts) (P : Profiles) (M : MaskIn) : Option MaskTab :=
  let forced := if M.force ≠ 0 then 1 else 0
  let count := if M.support ≠ 0 then K.small else 1
  let stride := Nat.log2 (M.n * (16 * M.n) ^ (M.k + count - 2 + forced) * 4 ^ (count - 1)) + 1
  let width := 2 ^ (stride * (M.after + 1))
  let word := fun (p : Nat × Nat) => p.1 + (p.2 <<< stride)
  -- data[bitset][c · count + m]
  let data := P.map fun group => group.foldl
    (fun g vm =>
      let v := vm.1
      let arrive := (List.range 4).foldl
        (fun s l => if M.support.testBit l then s + word (v.getD (l + 1) (0, 0)) else s) 0
      let start := vm.2 * (if M.force ≠ 0 then word (v.getD M.force (0, 0)) else 1)
      vadd g (gridAll count width (word (v.getD 0 (0, 0))) arrive M.k start))
    []
  (List.range M.k).mapM fun c => (List.range count).mapM fun m =>
    let raw := data.map fun g => g.getD (c * count + m) 0
    let total := raw.getD 0 0
    match pack raw with
    | none => none
    | some direct =>
      let den := M.n * (16 * M.n) ^ (c + m + forced) * (2 * K.b) ^ m * fact m
      (List.range (min (c + m + forced) M.after + 1)).mapM fun h =>
        let fs := direct.map fun v => (v >>> (stride * h)) % 2 ^ stride
        if fs.foldl (· + ·) 0 = (total >>> (stride * h)) % 2 ^ stride then
          let z := fs.map fun t => cdiv (t * M.law) den
          some ((z.zipIdx).foldl (fun s p => s + (p.1 <<< (K.field * p.2))) 0, z.foldl (· + ·) 0)
        else none

/-- The inputs of `core`: the entering and exit limits of the book, the sites,
the forced day (encoded), the caps, and the word-law table of each day
(encoded), looked up by `tabs.getD d []`. -/
structure CoreIn where
  k : Nat
  after : Nat
  sites : List Nat
  force : Nat
  hi : Nat
  lo : Nat
  tabs : List MaskTab

def fields (K : Consts) (v : Nat) : List Nat :=
  (List.range 16).map fun i => (v >>> (K.field * i)) % 2 ^ K.field

/-- The sums at one entering and exit count: the two tagged totals and the
bound on the field sums. -/
def cell (K : Consts) (C : CoreIn) (rows : List (List Weight)) (c h : Nat) :
    Nat × Nat × Nat :=
  let forced := if C.force ≠ 0 then 1 else 0
  let active := if C.sites.any (· ≠ 0) then K.small else 1
  -- `start = h - c - forced` may be negative; `m` runs over
  -- `max(start, 0) ≤ m < min(start + hi + 1, active)`.
  (List.range active).foldl
    (fun acc m =>
      if h ≤ m + c + forced ∧ m + c + forced ≤ h + C.hi then
        let tag := if C.lo = 0 ∨ h + C.lo < m + c + forced then 1 else 0
        (rows.getD m []).foldl
          (fun acc w =>
            let vw := (C.tabs.getD w.1 []).get c h w.2.1
            if tag = 0 then (acc.1 + w.2.2 * vw.1, acc.2.1, acc.2.2 + w.2.2 * vw.2)
            else (acc.1, acc.2.1 + w.2.2 * vw.1, acc.2.2 + w.2.2 * vw.2))
          acc
      else acc)
    (0, 0, 0)

/-- `core`: the mask-weighted rows with nonzero total, or `none` if a field
sum may carry (the Python's assertion `bound ≤ R.MASK`). -/
def core (K : Consts) (C : CoreIn) : Option (List CoreRow) :=
  let forced := if C.force ≠ 0 then 1 else 0
  let active := if C.sites.any (· ≠ 0) then K.small else 1
  (List.range C.k).foldlM
    (fun out c =>
      let rows := (weights K C.sites c C.force).take active
      (List.range (min (c + forced + active) (C.after + 1))).foldlM
        (fun out h =>
          let t := cell K C rows c h
          if t.2.2 < 2 ^ K.field then
            some (out ++ (if t.1 = 0 then [] else [(c, h, 0, fields K t.1)]) ++
              (if t.2.1 = 0 then [] else [(c, h, 1, fields K t.2.1)]))
          else none)
        out)
    []

/-- `step`: multiply the polynomial `v` by `x + y z`. -/
def step (v : List Nat) (x y : Nat) : List Nat :=
  match v with
  | [] => []
  | a :: _ => a * x :: (v.zip (v.tail ++ [0])).map (fun p => p.2 * x + p.1 * y)

/-- The inputs of `tail`: the entering and exit limits, the number of counts
before and after the block, the support bits of the sites, the forced day
(encoded), the caps. -/
structure TailIn where
  k : Nat
  l : Nat
  before : Nat
  after : Nat
  support : Nat
  force : Nat
  hi : Nat
  lo : Nat

/-- The tail terms at one entering count `c` and `m` extra arrivals, from the
polynomial `v`. -/
def tailCell (K : Consts) (T : TailIn) (forced c m : Nat) (v : List Nat) : List TailRow :=
  if T.k ≤ c ∨ K.small ≤ m then
    let div := 16 ^ (c + m + forced) * K.ratio ^ (c - T.k) * (2 * K.b * K.u) ^ m *
      fact m
    let scale := K.mass / div
    ((v.take (T.after + 1)).zipIdx).filterMap fun p =>
      let d := c + m + forced - p.2
      if p.1 ≠ 0 ∧ d ≤ T.hi then
        some (min c T.k, min p.2 T.l, (if T.lo = 0 ∨ T.lo < d then 1 else 0),
          [(m, scale * p.1 * K.ratio ^ (p.2 - T.l))])
      else none
  else []

/-- `tail`: the mask-free terms by entering count, exit count and exit test.
Terms with the same key are listed separately; `matrix` sums them. -/
def tail (K : Consts) (T : TailIn) : List TailRow :=
  let forced := if T.force ≠ 0 then 1 else 0
  let zz := (List.range 4).foldl (fun s i => if T.support.testBit i then s + 2 * 2 ^ i else s) 0
  let xx := 16 * (List.range 4).countP (fun i => T.support.testBit i) - zz
  let p0 := if T.force ≠ 0 then step [1] (16 - 2 * 2 ^ (T.force - 1)) (2 * 2 ^ (T.force - 1))
    else [1]
  let ms := if T.support ≠ 0 then 15 - forced else 1
  ((List.range (min (T.before + 1) 29)).foldl
    (fun (acc : List TailRow × List Nat) c =>
      let inner := (List.range ms).foldl
        (fun (a : List TailRow × List Nat) m =>
          (a.1 ++ tailCell K T forced c m a.2, step a.2 xx zz))
        ([], acc.2)
      (acc.1 ++ inner.1, step acc.2 15 1))
    ([], p0)).1

/-- The divisibility the Python asserts for every tail scale. -/
def tailExact (K : Consts) (T : TailIn) : Bool :=
  let forced := if T.force ≠ 0 then 1 else 0
  let ms := if T.support ≠ 0 then 15 - forced else 1
  (List.range (min (T.before + 1) 29)).all fun c => (List.range ms).all fun m =>
    !(T.k ≤ c ∨ K.small ≤ m) ||
      K.mass % (16 ^ (c + m + forced) * K.ratio ^ (c - T.k) * (2 * K.b * K.u) ^ m *
        fact m) == 0

end Uniform2752InteriorBandCore
