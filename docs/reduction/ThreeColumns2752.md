# Total selectors for both three-column tables

In Uniform2752InteriorBandSieveMinimal define

```lean
def select3 (height : Nat) (rows : List (List (Nat × Nat)))
    (r c : Nat) : List (Nat × Nat) :=
  if r < height ∧ c < 3 then rows.getD (3*r+c) [] else []
```

In Uniform2752InteriorBandSieveMinimalLookup define

```lean
def replayAggregate (z : Nat) : List (List (Nat × Nat)) :=
  (List.range 3).flatMap fun e => (List.range 3).map fun h => aggregateRows z e h
```

In each MinimalTable module retain computed and put
`def tab := select3 7 computed`. In each AggData module let computed
be the evaluated replayAggregate at that module's numeral z and put
`def tab := Uniform2752InteriorBandSieveMinimal.select3 3 computed`.
Keep both tab_ok statements and kernel decisions verbatim.

The flat map of the first k rows has length 3k by induction, since
the next block maps a list of length three. Appending the next block
preserves the first 3k elements and puts columns 0, 1, 2 at indices
3k, 3k+1, 3k+2. Thus every in-range pair selects exactly its former
entry, including when the selected list itself is empty. For an
out-of-range pair the original match used the default empty list.
The column test is necessary. With two rows and entry [ (0,1) ] at
row 1 column 0, an unchecked index for row 0 column 3 returns that
entry where the old match returned the empty list.

This alternative removes the t00 through t62 and d00 through d22
intermediate names in their respective modules. No qualified use
was found elsewhere in the Uniform2752 sources. Count the shared
selectors with the seven modules of each family and check the entire
front walk. The generator compares the finite match arms and offsets
with their original order before replacing the definitions.
