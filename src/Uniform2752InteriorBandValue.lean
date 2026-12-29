/-
The interior band value as a computable recursion over explicit block inputs.

This mirrors `value` in docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py
line for line. The inputs are the quantities that the rest of the band
computation produces: for each block, from b = 10 down to b = 0, and each
incoming flag, the plain block matrix, the local free and forced variants keyed
by their change index d, and at the first-date block the mixing rows. The
terminal vectors for flags 0 and 4 and the initial vector complete the data.

`value` returns the scaled numerator x of one band, the same natural number that
the Python `value` returns, so the band's probability is x / (u^q * 2^200).
-/

namespace Uniform2752InteriorBandValue

/-- One entry of a block matrix row: the exit count `h` and the six weights.
`a`, `b`, `t` multiply the left, right and larger child values of all paths;
`x`, `y`, `z` the same for paths that are new at this block. -/
structure Entry where
  h : Nat
  a : Nat
  b : Nat
  t : Nat
  x : Nat
  y : Nat
  z : Nat

/-- A block matrix: one row per entering count `c`. -/
abbrev Op := List (List Entry)

/-- A value vector: for each count, the pair (all paths, paths over the
previous limit). -/
abbrev Vec := List (Nat × Nat)

/-- Vectors keyed by flag. -/
abbrev Flags := List (Nat × Vec)

def lookup (V : Flags) (f : Nat) : Option Vec :=
  (V.find? (fun p => p.1 == f)).map (·.2)

def at0 (v : Vec) (h : Nat) : Nat × Nat := v.getD h (0, 0)

/-- One row of `advance`: the pair (total, over) for one entering count. -/
def advRow (left right : Vec) (row : List Entry) : Nat × Nat :=
  row.foldl
    (fun acc e =>
      let l := at0 left e.h
      let r := at0 right e.h
      let new := e.x * l.1 + e.y * r.1 + e.z * max l.1 r.1
      (acc.1 + e.a * l.1 + e.b * r.1 + e.t * max l.1 r.1 + new,
       acc.2 + e.a * l.2 + e.b * r.2 + e.t * max l.2 r.2 + new))
    (0, 0)

/-- Propagate all paths and those that exceed a preceding limit. The left
child of flag `f` is `2f mod 8`, the right child `2f + 1 mod 8`, which falls
back to the left one when absent. -/
def advance (op : Op) (V : Flags) (f : Nat) : Vec :=
  let left := (lookup V (2 * f % 8)).getD []
  let right := (lookup V ((2 * f + 1) % 8)).getD left
  op.map (advRow left right)

def cdiv (n d : Nat) : Nat := (n + d - 1) / d

def rounded (den : Nat) (v : Vec) : Vec := v.map fun p => (cdiv p.1 den, cdiv p.2 den)

/-- The inputs of one incoming flag at one block. `locals` holds the free
variants at their change index `d` and the forced ones at `d + 6`. `mix` is
used only at the first-date block: row `c` holds the weights indexed by `d`. -/
structure FlagIn where
  f : Nat
  plain : Op
  locals : List (Nat × Op)
  mix : List (List Nat)

structure BlockIn where
  first : Bool
  flags : List FlagIn

/-- Changes carried from the previous block: change index to flag vectors. -/
abbrev Changes := List (Nat × Flags)

def mixRow (extra : List (Nat × Vec)) (c : Nat) (mix : List Nat) : Nat × Nat :=
  extra.foldl
    (fun acc dv =>
      let p := at0 dv.2 c
      let w := mix.getD dv.1 0
      (acc.1 + p.1 * w, acc.2 + p.2 * w))
    (0, 0)

def addChange (Z : Changes) (d f : Nat) (v : Vec) : Changes :=
  match Z.find? (fun p => p.1 == d) with
  | some _ => Z.map fun p => if p.1 == d then (p.1, p.2 ++ [(f, v)]) else p
  | none => Z ++ [(d, [(f, v)])]

/-- One flag at one block: its new vector and the changes it passes on. -/
def flagStep (den front : Nat) (V : Flags) (Z : Changes) (first : Bool) (fi : FlagIn) :
    Vec × List (Nat × Vec) :=
  let a := advance fi.plain V fi.f
  let extra := Z.map (fun dz => (dz.1, advance fi.plain dz.2 fi.f)) ++
    fi.locals.map (fun dop => (dop.1, advance dop.2 V fi.f))
  if first then
    let all := (0, a) :: extra
    (rounded (den * front) ((fi.mix.zipIdx).map fun p => mixRow all p.2 p.1), [])
  else
    (rounded den a, extra.map fun dv => (dv.1, rounded den dv.2))

def blockStep (den front : Nat) (st : Flags × Changes) (B : BlockIn) : Flags × Changes :=
  B.flags.foldl
    (fun acc fi =>
      let r := flagStep den front st.1 st.2 B.first fi
      (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2))
    ([], [])

/-- The band numerator. `blocks` runs from b = 10 down to b = 0. The result is
`none` when changes are left over after block 0, which the Python asserts never
happens. -/
def value (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn) (initial : List Nat) :
    Option Nat :=
  let st := blocks.foldl (blockStep den front) ([(0, T0), (4, T4)], [])
  if st.2.isEmpty then
    some ((initial.zip ((lookup st.1 0).getD [])).foldl (fun s p => s + p.1 * p.2.2) 0)
  else none

end Uniform2752InteriorBandValue
