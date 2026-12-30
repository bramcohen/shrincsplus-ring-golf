# Indexing physical cache observations

Use the ordered widths of NonceCount2752. At each packed place p
the 2 half sites of owner o have numbers 2o and 2o+1 in row 0.
Its four quarter sites have numbers 4o through 4o+3 in row 1.
The sector numbers are 0,1 and 2,3,4,5 respectively. The stored degree
e corresponds to trajectory index 7−e. In the Nonce.Count namespace use

```lean
structure Block (p : P) where
  success : Prop
  live : (o : Owner p) → (t : Fin 6) → Finset (Rank p t)
  fill : (o : Owner p) → (t : Fin 6) → Rank p t → Fill
  chosen : (o : Owner p) → (t : Fin 6) → Option (Rank p t)

def Block.values {p : P} (b : Block p) (q : Hash) (o : Owner p)
    (t : Fin 6) (d : Fin 8) :=
  (b.live o t).toList.map fun i => (b.fill o t i).label q (7-d.val)
```

Use one list position per live rank. Do not deduplicate after applying
label. In particular two ranks with equal values are still detected by
the active test. Take the choice from the retained pointer, retaining
a chosen label only when its rank is live.

Decode a slot at p by dividing its site number by 2 for row zero and
4 for row one. The quotient is the owner. The remainder plus the
sector offset is the sector. Reject out-of-range owners, rows and
degrees. On row zero also reject degree zero, since it is fixed.
If no place has the given position use the empty list and no selection.
Otherwise choose the unique such p by Physical.position_inj. At a
slot whose position is widen (packed p) this lookup is exactly the
decoder at p. Thus its label list is empty or Block.values at the
decoded owner, sector and trajectory index. Its chosen entry uses
the same decoder. These facts apply without any injectivity assumption
on the labels. They are sufficient to apply W22's enumeration
injection for Count.Extracts.

Separate the request lists and reply functions from the slot fields.
For given lists the two input types are exactly the subtypes of labels
in those lists. Use those inputs unchanged in the cache. The success
predicate is the block success field. In particular the projected
success is definitional and independent of the no-duplicate test.
Two block families with the same success, values and chosen labels at
a place give the same activity and slot projections there, even when
their request/reply lists differ. This follows by the position lookup
and case analysis on the decoder. Together with equal hidden
predicates there this gives Supplier.Agrees.
