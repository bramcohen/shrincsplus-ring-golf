import Uniform2752InteriorBandValue

/-!
The block matrix of one block and flag, computed from its slot prices, its
arrival sites and the mask-weighted core and tail rows.

This mirrors `matrix` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py
with `masks`, `products` and `split` from
docs/reduction/scripts/Uniform2754WorkerThreeInteriorWords.py and `Slot.excluding`
from docs/reduction/scripts/Uniform2754WorkerThreeInteriorPrices.py. The rows of
`core` and `tail` are inputs here; their computation from the word laws is a
separate stage.

`Uniform2752InteriorBandMatrix.value` is `Uniform2752InteriorBandValue.value`
with every block matrix computed by `matrix`.
-/

namespace Uniform2752InteriorBandMatrix
open Uniform2752InteriorBandValue

/-- A slot price: the fee and the largest site it covers. -/
structure Slot where
  fee : Nat
  maximum : Nat

/-- `Slot.excluding`: the fee scaled by the share of the site left after
`count` arrivals of width `u`. -/
def Slot.excluding (u : Nat) (s : Slot) (count : Nat) : Nat :=
  if s.maximum = 0 then 0 else cdiv (s.fee * (s.maximum - u * count)) s.maximum

/-- Constants of the block matrix: the unit charge, the exit ratio, the arrival
width and the factor `MASS / R.MASS` between the matrix and core scales. -/
structure Consts where
  cost : Nat
  ratio : Nat
  u : Nat
  scale : Nat

/-- One mask-weighted core row: entering count, exit count, tag, 16 fields. -/
abbrev CoreRow := Nat × Nat × Nat × List Nat

/-- One tail row: entering count, exit count, tag, and (power, count) terms. -/
abbrev TailRow := Nat × Nat × Nat × List (Nat × Nat)

/-- The inputs of one block matrix. `k` and `l` are the entering and exit
limits of the book, `book0` says whether the book is the top one, `rel` the
position of the first date relative to the block (from -1 to 4), `last`
whether the block is one of the last two, `free` the freed mask bit. -/
structure MatIn where
  k : Nat
  l : Nat
  book0 : Bool
  sites : List Nat
  slots : List Slot
  rel : Int
  last : Bool
  free : Nat
  core : List CoreRow
  tail : List TailRow

/-- The charge of slot `i` at entering count `c` and exit count `h`. -/
def charge (K : Consts) (M : MatIn) (c h i : Nat) : Nat :=
  if (i : Int) = M.rel then K.cost
  else
    let s := M.slots.getD i ⟨0, 0⟩
    s.excluding K.u (if (i : Int) < M.rel then c else h)

/-- `products` of `masks`: the cost of mask `m` is the product over the four
slots of the slot charge where the bit is set and the unit charge elsewhere;
zero for masks missing the required bit. Listed for `m = 0, ..., 15`. -/
def products (cost required : Nat) (fees : List Nat) : List Nat :=
  let v := fees.foldl (fun v k => v.map (· * cost) ++ v.map (· * k)) [1]
  if required = 0 then v
  else v.zipIdx.map fun p => if p.2 &&& required = 0 then 0 else p.1

def required (M : MatIn) : Nat := if 0 ≤ M.rel ∧ M.rel < 4 then 2 ^ M.rel.toNat else 0

/-- `masks`: the mask costs at entering count `c` and exit count `h`. -/
def masks (K : Consts) (M : MatIn) (c h : Nat) : List Nat :=
  products K.cost (required M) ((List.range 4).map (charge K M c h))

/-- The mask costs reindexed by `m ↦ m &&& ~n` for a single bit `n`: in each
run of `2n` masks, the first `n` costs twice. `fuel` bounds the number of runs. -/
def clearBit (n : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, v@(_ :: _) => v.take n ++ v.take n ++ clearBit n f (v.drop (2 * n))

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- `split` given the mask costs: the masks of the row weighted by their costs,
the freed bit cleared; when not in the last two blocks, the quiet mask is split
off. -/
def splitWith (M : MatIn) (cost row : List Nat) : Nat × Nat :=
  let total := dot row (if M.free = 0 then cost else clearBit M.free 16 cost)
  if M.last then (total, 0)
  else
    let quiet := required M
    let clean := row.getD quiet 0 * cost.getD quiet 0
    (clean, total - clean)

def split (K : Consts) (M : MatIn) (c h : Nat) (row : List Nat) : Nat × Nat :=
  splitWith M (masks K M c h) row

/-- The weights of one entry placed at position `i` of `(a, b, t, x, y, z)`. -/
def unit6 (h i v : Nat) : Entry :=
  ⟨h, if i = 0 then v else 0, if i = 1 then v else 0, if i = 2 then v else 0,
    if i = 3 then v else 0, if i = 4 then v else 0, if i = 5 then v else 0⟩

def add6 (e f : Entry) : Entry :=
  ⟨e.h, e.a + f.a, e.b + f.b, e.t + f.t, e.x + f.x, e.y + f.y, e.z + f.z⟩

/-- The contributions of one core row: none when both parts vanish, else the
two parts at the row's tag, scaled, at entering count `c` and exit count
`min h l`. -/
def coreParts (K : Consts) (M : MatIn) (r : CoreRow) : List (Nat × Entry) :=
  let (c, h, tag, raw) := r
  let ab := split K M c h raw
  if ab.1 = 0 ∧ ab.2 = 0 then []
  else
    let sc := K.ratio ^ (h - M.l) * K.scale
    [(c, add6 (unit6 (min h M.l) (tag * 3) (ab.1 * sc)) (unit6 (min h M.l) (tag * 3 + 1) (ab.2 * sc)))]

/-- The contribution of one tail row: the capped product of the slot fees
times the tail polynomial at the largest remaining site. -/
def tailParts (K : Consts) (M : MatIn) (cap : Nat) (r : TailRow) : List (Nat × Entry) :=
  let (c, h, tag, terms) := r
  let p := M.sites.foldl max 0 - K.u * c
  let extra := terms.foldl (fun s t => s + t.2 * p ^ t.1) 0
  if extra = 0 then [] else [(c, unit6 h (tag * 3 + 2) (cap * extra))]

/-- One matrix row: the contributions at entering count `c`, summed by exit
count. Exit counts with no contribution have no entry. Entries are ordered by
exit count; the Python orders them by first contribution, which `advance` does
not see. -/
def gather (l : Nat) (parts : List Entry) : List Entry :=
  (List.range (l + 1)).filterMap fun h =>
    match parts.filter (fun e => e.h == h) with
    | [] => none
    | e :: es => some (es.foldl add6 e)

/-- `matrix`: the block matrix, one row per entering count. -/
def matrix (K : Consts) (M : MatIn) : Op :=
  let cap := M.slots.foldl (fun p s => p * max K.cost s.fee) 1
  let parts := M.core.flatMap (coreParts K M) ++ M.tail.flatMap (tailParts K M cap)
  (List.range (M.k + if M.book0 then 0 else 1)).map fun c =>
    gather M.l ((parts.filter (fun p => p.1 == c)).map (·.2))

/-- The inputs of one flag: the plain matrix and the local variants keyed by
their change index, and the first-date mixing rows. -/
structure FlagSrc where
  f : Nat
  plain : MatIn
  locals : List (Nat × MatIn)
  mix : List (List Nat)

structure BlockSrc where
  first : Bool
  flags : List FlagSrc

def toBlock (K : Consts) (B : BlockSrc) : BlockIn :=
  ⟨B.first, B.flags.map fun F =>
    ⟨F.f, matrix K F.plain, F.locals.map (fun p => (p.1, matrix K p.2)), F.mix⟩⟩

/-- The band numerator with every block matrix computed by `matrix`. -/
def value (K : Consts) (den front : Nat) (T0 T4 : Vec) (blocks : List BlockSrc)
    (initial : List Nat) : Option Nat :=
  Uniform2752InteriorBandValue.value den front T0 T4 (blocks.map (toBlock K)) initial

end Uniform2752InteriorBandMatrix
