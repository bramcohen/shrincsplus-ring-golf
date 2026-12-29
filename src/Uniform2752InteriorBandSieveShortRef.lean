import Uniform2752InteriorBandSieveBinsRef

/-!
Reference forms of `short_sets()`, `classify`, `images`, `delete`,
`completions()` and `menus(q)` of
docs/reduction/scripts/Uniform2754WorkerThreeEarlySieve.py.

`chains d last1 prior1 zero` lists, as arc lists, every chain of at most `d`
more arcs from a state of `Uniform2752InteriorBandSieveRef.minList` (same
states, same steps). `shortSets` keeps the chains of at most `MAXM = 5` arcs
with uncovered length at most `MAXG = 36`: Python's `walk` yields exactly these
(its `best` test only prunes branches that cannot yield), one per chain, in
another order.

A bin of `completions()` is a `BinKey` `(rest, ages, mult, col, fee)` with the
set `profilesOf` of its profiles `(m, g, eta, images)`. Python merges the bins
with equal `(len ages, profiles)` and sums `fee · mult` per column; `menus(q)`
merges further by the set `menuOf` of `(m, g, mandatory)`. The sieve takes a
maximum over a menu's items and multiplies by the summed coefficient, so
per-bin terms summed are the same as Python's merged ones.

`menus` depends on `q` through `caps(q)`, which reads `known(q)`: here `K` is
that table, as a function.
-/

namespace Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef

def MAXM : Nat := 5
def MAXG : Nat := 36

def childPrior1 (last1 : Nat) : Nat := if last1 = 0 then 0 else hiOf last1 + 1

/-- Every chain of at most `d` more arcs from a state, as its arcs. -/
def chains : Nat → Nat → Nat → Bool → List (List Nat)
  | 0, _, _, _ => [[]]
  | d + 1, last1, prior1, zero => [] :: (List.range NA).flatMap fun j =>
      if ok last1 prior1 zero j = true then
        (chains d (j + 1) (childPrior1 last1) (zero || age j == 0)).map (j :: ·)
      else []

/-- Uncovered length of a chain whose arcs start after right end `v`. -/
def gapFrom : Nat → List Nat → Nat
  | v, [] => width - v
  | v, j :: p => (lo j - v) + gapFrom (hi j) p

def gapOf (p : List Nat) : Nat := gapFrom 0 p

/-- `short_sets()`. -/
def shortSets : List (List Nat) := (chains MAXM 0 0 false).filter fun p => decide (gapOf p ≤ MAXG)

/-! ## classify -/

/-- The uncovered intervals. -/
def intervals : Nat → List Nat → List (Nat × Nat)
  | v, [] => if v < width then [(v, width)] else []
  | v, j :: p => (if v < lo j then [(v, lo j)] else []) ++ intervals (hi j) p

def lastHi : Nat → List Nat → Nat
  | v, [] => v
  | _, j :: p => lastHi (hi j) p

/-- `a + 1`: the first age when the chain starts at 0. -/
def firstAge1 : List Nat → Nat
  | [] => 0
  | j :: _ => if lo j = 0 then age j + 1 else 0

/-- `z + 1`: the last age when the chain ends at 128. -/
def lastAge1 (p : List Nat) : Nat :=
  match p.getLast? with
  | none => 0
  | some j => if lastHi 0 p = width then age j + 1 else 0

/-- `min([2] + ages)`. -/
def least (p : List Nat) : Nat := p.foldl (fun m j => min m (age j)) 2

/-! ## images -/

def RES : Nat := 2049

def mask : Nat := 2 ^ RES - 1

/-- `block(l, u, h)`: the residues mod 2049 of the gap `[l, u)` at scale `h`. -/
def block (l u h : Nat) : Nat :=
  let length := (u - l) * 2 ^ (h + 2)
  let start := (l * 2 ^ (h + 2)) % RES
  if RES ≤ length then mask else
    let z := (2 ^ length - 1) * 2 ^ start
    (z &&& mask) ||| (z >>> RES)

/-- Number of one bits, for numbers below `2^f`. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => n % 2 + popc f (n / 2)

/-- `images(intervals)`: the image sizes at `h = 2, …, 6`. -/
def images (ivs : List (Nat × Nat)) : List Nat :=
  (List.range 5).map fun k => popc (RES + 1) (ivs.foldl (fun z iv => z ||| block iv.1 iv.2 (k + 2)) 0)

/-! ## delete -/

def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

def sortNat (l : List Nat) : List Nat := l.foldr insertSorted []

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The orderings of a multiset of erased ages, each weighted `2^(age+1) - 1`. -/
def mult (ages : List Nat) : Nat :=
  fact ages.length / ((List.range 6).map fun a => fact (ages.count a)).prod *
    (ages.map fun a => 2 ^ (a + 1) - 1).prod

/-- The interior arcs of age at least 3. -/
def canDel (p : List Nat) : List Nat :=
  p.filter fun j => decide (0 < lo j) && decide (hi j < width) && decide (3 ≤ age j)

/-- `delete(p)`: every choice of erased arcs, as `(rest, sorted ages, mult)`. -/
def deleteRef (p : List Nat) : List (List Nat × List Nat × Nat) :=
  (subs (canDel p)).map fun chosen =>
    (p.filter fun j => !chosen.contains j, sortNat (chosen.map age), mult (chosen.map age))

/-! ## completions and menus -/

/-- `(m, g, eta, images)`. -/
abbrev Profile := Nat × Nat × Nat × List Nat

/-- `(rest, ages, mult, col, fee)`. -/
abbrev BinKey := List Nat × List Nat × Nat × Nat × Nat

def profile (p : List Nat) : Profile :=
  (p.length, gapOf p, eta (firstAge1 p) (lastAge1 p), images (intervals 0 p))

def colOf (p : List Nat) : Nat := 7 * least p + lastAge1 p

def feeOf (p : List Nat) : Nat := fee (firstAge1 p) (lastAge1 p)

/-- Every (bin, profile) pair that `completions()` adds. -/
def entries : List (BinKey × Profile) :=
  (shortSets.filter fun p => !(p.length == 3 && gapOf p == 0)).flatMap fun p =>
    (deleteRef p).map fun r => ((r.1, r.2.1, r.2.2, colOf p, feeOf p), profile p)

def dedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

/-- The bins of `completions()`. -/
def binKeys : List BinKey := dedup (entries.map (·.1))

/-- The profiles of a bin. -/
def profilesOf (k : BinKey) : List Profile := dedup ((entries.filter fun x => x.1 == k).map (·.2))

/-- `caps(q)`, with `K = known(q)`. -/
def capsOf (q : Nat) (K : Nat → Nat) : List Nat :=
  (List.range 5).map fun k =>
    ((List.range (if q ≤ 28 then 28 else 26)).map fun j => K (j + 10 + (k + 2))).foldl max 0 +
      q * (2 ^ (k + 2) - 1)

def ceildivI (n : Int) (d : Nat) : Int := (n + d - 1) / d

/-- `mandatory(q, image, eta)`. -/
def mandatory (caps : List Nat) (img : List Nat) (eta' : Nat) : Int :=
  let v := (List.range 5).map fun k => ceildivI ((img.getD k 0 : Int) - caps.getD k 0) (2 ^ (k + 2))
  v.tail.foldl max (v.headD 0) - 4 * eta'

/-- The menu of a bin: its profiles as `(m, g, mandatory)`. -/
def menuOf (caps : List Nat) (k : BinKey) : List (Nat × Nat × Int) :=
  dedup ((profilesOf k).map fun x => (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))

end Uniform2752InteriorBandSieveShortRef
