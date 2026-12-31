# Two bounded lookups for the six packed planes

Use 7377c550e and the triangular matches of ReaderSmallArms2752 at
1d0a7c47a. Extend ShrinkSmallPlane2752 under its existing namespace.

```lean
def planeRows (u b L t : Nat) : List (List Nat) :=
  (List.range L).map fun x => (List.range L).map fun y =>
    if max x y = L-1 ∨ x+y ≤ t then packedPlane u b L x y else 0
```

In Uniform2754.Small.Packed.Dense.S0 with the existing open use

```lean
private def rows : List (List Nat) := eval% (planeRows 16 0 9 8)
def data (x y : ℕ) : ℕ := (rows.getD x []).getD y 0
theorem passed (k : ℕ) (hk : k ≤ 8) : replay 0 9 data k = true
```

Retain the separate physical check in ChainBins.Spill

```lean
theorem plane0 : checkedPlane 0 Dense.S0.data = true
```

Repeat for the other indices using (16,1,8,9), (32,1,8,9),
(64,1,8,9), (16,2,10,12) and (16,8,9,12).

Lookup in a map over range L yields the applied function at any
index below L by the range indexing law and map indexing. At or
above L, map preserves length, so getD yields the supplied default.
Apply this twice. An invalid x gives an empty row and hence zero
for every y. Invalid y also gives zero. In bounds, the body uses
precisely the old matched pairs. I enumerated the arms and compared
all seven literal arguments in order. The six lists have 60, 58,
58, 58, 90 and 78 matches, omitting 21, 6, 6, 6, 10 and 3 entries.
The disjunction retains the final row and column even at (8,8) in
the first table. No property of omitted packedPlane values is needed.

Keep every replay and slab test. These check the resulting constants
independently. The former 402 applications to packedPlane remain,
now grouped into six evaluations. Lookup cost changes, so measure
both families. Count only the built modules and the helper increment
against W19.53. The replay statements remain unchanged.
