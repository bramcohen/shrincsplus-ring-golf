# The eleven dated blocks never return none

Use InteriorFold.Bands.Dated. The construction follows value in
Uniform2754WorkerThreeInteriorFold.py. In this note M abbreviates
Uniform2752InteriorBandMatrix. A flag source supplies its plain MatIn,
the free MatIn for each position, a forced operation when the site
exists, and a mixing row list. The only arbitrary data are prices and
operations. They cannot affect success.

```lean
structure Flag where
  f : Nat
  plain : M.MatIn
  free : Nat → M.MatIn
  forced : Nat → Option M.MatIn
  mix : List (List Nat)

structure Data where
  den : Nat
  T0 : Vec
  T4 : Vec
  flags : Nat → List Flag

def mk : M.Consts := ⟨2^88,16,32,3963617280⟩

def inputs (k : Fin 3) (q : ℕ) (c : Case) (a : Data) : Inputs where
  den := a.den
  front := 2^231
  T0 := a.T0
  T4 := a.T4
  blocks := ((List.range 11).reverse.map (block c a)).map (M.toBlock mk)
  initial := (List.range 29).map (Boundary.binomial (16*2^k.val) q)

abbrev Supply := Fin 3 → ℕ → Case → ℕ → Data
def kernel (s : Supply) : Kernel := fun k q c prev =>
  ((inputs k q c (s k q c prev)).roundedValue).getD 0

theorem initial (k : Fin 3) (q : ℕ) (c : Case) (a : Data) :
    Boundary.Initial (16*2^k.val) q (inputs k q c a).initial

theorem receipt (s : Supply) (k : Fin 3) (q : ℕ) (c : Case)
    (hc : c ∈ cases selected k q) :
    let p := inputs k q c (s k q c (previous k q c))
    RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial ∧
      p.roundedValue = some (kernel s k q c (previous k q c))
```

For j the last coordinate of c, emit a local at block b and position
l < 4 precisely when j < 4b+l ≤ j+last, where last is two for
triples and six otherwise. Its key is 4b+l−j. Append a forced variant
at key plus six exactly when the option is present. Set the first bit
at j/4 only and use no mix outside that block.

If b < j/4 then 4b+l ≤ j. All emitted lists are empty, so a clean
input remains clean. Induct on n in the reverse traversal of range n
up to j/4 to prove cleanliness from a clean start. For n > j/4
induct again, now with arbitrary incoming bit. At the successor step
either the new head is the first block, resetting the bit before
the clean suffix, or the tail contains the first block and the
induction hypothesis ignores the new bit. Every selected date lies
in Ico with upper endpoint 28, so j/4 < 11. Apply sourceRecur of
JointResidual2752. Its witness gives the equality with some of the
defaulted result by rewriting the option. The fallback zero can
never conceal a failure on a selected case. The initial vector proof
is indexed reading of the mapped range.

This supplies the recur and eval fields uniformly in the operation
data. PhysicalDate, MixFit, EntryFit and the actual prices still
require a concrete supply.
