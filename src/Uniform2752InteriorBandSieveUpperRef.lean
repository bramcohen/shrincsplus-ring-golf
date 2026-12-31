import Uniform2752InteriorBandSieveBinsRef
import Uniform2752InteriorBandSieveShortRef

/-!
Reference forms of `small`, `levels`, `add_short`, `sieve` and `upper` of
docs/reduction/scripts/Uniform2754WorkerThreeEarlySieve.py, over the
reference `bins`, `gaps()`, `completions()` and `menus` and a given
`known(q)` (the argument `K`, as in `capsOf`).

Differences of form only:
* `bins(i)` is read through the coefficient function `bins`, row by row
  over every `low ≤ 128` and every key `(M, eta)` with `M < 34`, `eta < 3`.
  A missing row or key has zero coefficients, and the running maximum of
  the sieve depends on `low` alone, so neither changes a sum.
* `add_short` sums over the bins of `completions()` before grouping them
  by menu. Grouping only collects columns of bins with the same maxima, and
  `ceildiv` is applied after the sum in both.
-/

namespace Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef

def B : Nat := 2048
def T : Nat := 26
def CUT : Nat := 7
def SCALE : Nat := 2 ^ 224

def ceildiv (x d : Nat) : Nat := (x + d - 1) / d

/-- `(k, d, num, den)`. -/
abbrev Tail := Nat × Nat × Nat × Nat

/-- `falling[j] = r (r-1) … (r-j+1)`, positive parts. -/
def falling (r : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => falling r j * (r - j)

/-- The `while` loop of `small`, with fuel `f ≥ q - m - k`. -/
def smallLoop (q r m g : Nat) (c : Int) (d : Nat) : Nat → Nat → Nat → Nat → Tail
  | 0, k, num, den => (k, d, num, den)
  | f + 1, k, num, den =>
    if (8 * k : Int) < c ∧ m + k < q then
      let x := (r - m - k) * 3 * (4 * g)
      let y := B * (c - 8 * k).toNat
      if y * d ≤ x * max d ((k + 1) * 1024) then (k, d, num, den)
      else smallLoop q r m g c d f (k + 1) (num * x) (den * y)
    else (k, d, num, den)

/-- `small(q, r, m, c, g, falling)`. -/
def small (q r m : Nat) (c : Int) (g : Nat) : Option Tail :=
  if q < m ∨ (8 * (q - m) : Int) < c then none
  else
    let d := max 1 (4 * g * T)
    some (smallLoop q r m g c d q 0 (falling r m) (B ^ m))

/-- The second loop of `levels`: the largest later level, with fuel. -/
def levelsTop (i k d : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, a, b => ceildiv (a * SCALE) b
  | f + 1, l, a, b =>
    if l < k then
      let p := (i + l + 1) * (k - l) * 1024
      let t := (l + 1) * d
      if p ≤ t then ceildiv (a * SCALE) b
      else levelsTop i k d f (l + 1) (a * p) (b * t)
    else ceildiv (a * SCALE) b

/-- The first loop of `levels`, at level `l`, with fuel. -/
def levelsLow (i k d : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, l, a, b => [levelsTop i k d k l a b]
  | f + 1, l, a, b =>
    if i + l < CUT then
      let v := ceildiv (a * SCALE) b
      if k < l + 1 then v :: List.replicate (CUT - i - l) 0
      else v :: levelsLow i k d f (l + 1) (a * ((i + l + 1) * (k + 1 - (l + 1)) * 1024)) (b * ((l + 1) * d))
    else [levelsTop i k d k l a b]

/-- `levels(i, tail)`: `CUT + 1 - min(i, CUT)` values. -/
def levels (i : Nat) (t : Tail) : List Nat := levelsLow i t.1 t.2.1 CUT 0 t.2.2.1 t.2.2.2

def vmax (a b : List Nat) : List Nat := List.zipWith max a b

/-- `profiles[(m, eta)]`: gaps in decreasing order with their tails. -/
def profilesFor (q r : Nat) (caps : List Nat) (m eta' : Nat) : List (Nat × Tail) :=
  if q < m then [] else
  (gapList m eta').reverse.filterMap fun g =>
    if m ≤ MAXM ∧ g ≤ MAXG then none
    else
      let c : Int := 4 * g - (caps.getD 0 0 / 4 : Nat) - 4 * eta'
      (small q r m c g).map fun t => (g, t)

/-- The running maximum at row `low` for `i > 0`: entries with gap `≥ low`. -/
def bestAt (i : Nat) (P : List (Nat × Tail)) (low : Nat) (n : Nat) : List Nat :=
  (P.filter fun e => decide (low ≤ e.1)).foldl (fun acc e => vmax acc (levels i e.2)) (List.replicate n 0)

/-- The `i = 0` value at row `low`: the entry with gap `low`, if any. -/
def bestZero (P : List (Nat × Tail)) (low : Nat) (n : Nat) : List Nat :=
  match P.find? (fun e => e.1 == low) with
  | some e => levels 0 e.2
  | none => List.replicate n 0

/-- `partial[j][col]` for `i`: the sum over keys and rows. -/
def partialRef (q r : Nat) (caps : List Nat) (i j col : Nat) : Nat :=
  let n := CUT + 1 - min i CUT
  ((List.range 34).map fun M => ((List.range 3).map fun eta' =>
    let P := profilesFor q r caps M eta'
    if P.isEmpty then 0 else
    ((List.range 129).map fun low =>
      let best := if i = 0 then bestZero P low n else bestAt i P low n
      best.getD j 0 * bins i M eta' low col).sum).sum).sum

/-- The sieve's main part of `H[h][col]`. -/
def mainH (q r : Nat) (caps : List Nat) (h col : Nat) : Nat :=
  ((List.range (1 + min q 33)).map fun i =>
    if min i CUT ≤ h then ceildiv (partialRef q r caps i (h - min i CUT) col) (FAR * NEAR * T ^ i) else 0).sum

/-- `terms(i, m, g, c)`. -/
def terms (q r i m g : Nat) (c : Int) : List Nat :=
  match small q r m c g with
  | some t => levels i t
  | none => []

/-- `mx` of a menu. -/
def mxOf (q r i : Nat) (menu : List (Nat × Nat × Int)) : List Nat :=
  menu.foldl (fun acc x => List.zipWith max acc ((terms q r i x.1 x.2.1 x.2.2) ++ List.replicate (CUT + 1 - i) 0))
    (List.replicate (CUT + 1 - i) 0)

/-- `extra[i][h][col]`. -/
def extraRef (q r : Nat) (caps : List Nat) (i h col : Nat) : Nat :=
  ((binKeys.filter fun k => k.2.1.length == i && k.2.2.2.1 == col).map fun k =>
    if i ≤ h then k.2.2.2.2 * k.2.2.1 * (mxOf q r i (menuOf caps k)).getD (h - i) 0 else 0).sum

/-- `H[h][col]`. -/
def HRef (q r : Nat) (caps : List Nat) (h col : Nat) : Nat :=
  mainH q r caps h col +
    ((List.range (MAXM + 1)).map fun i => ceildiv (extraRef q r caps i h col) (FAR * NEAR * T ^ i)).sum

/-- `sieve(q, r)`: three rows, by earliest age, of seven values, by near age. -/
def sieveRef (q r : Nat) (K : Nat → Nat) : List (List Nat) :=
  let caps := capsOf q K
  (List.range 3).map fun first => (List.range 7).map fun z =>
    ((List.range (CUT + 1)).map fun h =>
      ((List.range 3).map fun f => if first ≤ f then HRef q r caps h (7 * f + z) else 0).sum).foldl max 0

/-- `upper(q, r, first, triple)`. -/
def upperRef (q r first : Nat) (triple : Bool) (K : Nat → Nat) : List Nat :=
  if triple then
    let x := ceildiv (r * (r - 1) * (r - 2) * SCALE) (B ^ 3)
    [0, if first = 0 then x else 0, x * (2 - first)]
  else (sieveRef q r K).getD (min first 2) []

end Uniform2752InteriorBandSieveUpperRef
