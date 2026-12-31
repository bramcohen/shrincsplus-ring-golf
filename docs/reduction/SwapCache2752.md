# Cache slices and alphabet runs on int3

Use the alphabet and cache group on the stage stack. The six
alphabet and 46 cache theorem headers match d567274d44 after
collecting the 41 tab proofs in their new modules. Each tab
retains its namespace and is imported into Alias29CachedRows.
The static root closure drops 142 evaluation modules (983892
bytes). Scanning the reverse dependencies of Alias29CachedRows
finds no use of the 142 lost evaluation theorem names.

For the alphabet enumerate the first three digits in increasing
lexicographic order. For sum s and cap c, accept precisely when
the fourth digit s-i-j-k is between zero and c. The guard uses
two digits and residual 22-i-j instead. Extract each multiplicity
from its three-bit field. Packing by right fold places each word
in the low sixteen bits and shifts its suffix up one word.
The generator compares the expansion with the original five
integers. This matters for the signer payload as well as for the
validity theorems. For example, retain

```lean
theorem topOK : ∀ i < 255, valid 7 8 (word top i) := by
  unfold valid
  decide +kernel
```

For the cache the key invariant in Alias29.FastRows.Slices is

```lean
theorem build_valid (n : Nat) (xs : List Row) (h : xs.all good = true) :
    (build n xs).valid
```

Induct on n generalizing xs. At depth zero or for fewer than
two rows the empty leaf stores its own computed value and a
nonempty leaf takes the first checked row. Otherwise partition
at floor(length/2). Reconstructing xs by append gives the two
all checks. Both children are valid by induction, which is the
fork validity predicate. This argument proves validity even if
depth cuts a list short. Here depth five suffices for at most
24 rows since the larger half has size at most the ceiling of
half the parent size. The sizes are bounded by 12, 6, 3, 2, 1.
Split each tab's check at 8 and 16 for kernel decisions. The
last tab has 18 entries. Recombine the 41 proofs in validRows,
then use the existing cache correctness theorem.

```lean
theorem readRows (q : Query) : known.read q = q.compute :=
  Cache.correct known validRows q
```

The separate weight replay checked all 978 ordered entries on
cee444f0a, identical to int3 for the four input files. Rebuild
the signer and product callers too, since the previous swaps
introduced additional imports.

## Isolated S11 comparison

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as the parent for
this comparison. The earlier stack above supplies the argument
only. Carry this supplier group and its lakefile entries alone.
Restore just the source and generator changes from 6131aa305.
Probe all 41 roots since the alphabet feeds the full graph.
Cache validity and the six alphabet statements are the caller
boundary. The evaluation lemmas in the excluded modules remain
available through their original modules. No source is deleted.
