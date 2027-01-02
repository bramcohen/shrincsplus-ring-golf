# Shifted paid upper cells read the snapshot reference

Let `j : PaidCell D p l` be an upper paid coordinate for a
layer `l` in HT2, HT1, or HT0. Its row classification is a top,
suffix, or branch address, respectively. A quarter query is a
ring query for some fitted place, so `Count.ringRowAt` classifies
it at a leaf address. These constructors are disjoint. Thus no
quarter query can name `j`, and `phiShift_off_quarter` says that
the actual seed-indexed shift leaves the reply at `j` unchanged.

The reference table of a snapshot is the ordinary table with the
coefficient requests installed. Every request has kind .prf by
`PlaceTop.classify_prf`. This kind is in `G2752`, so `hG` says
that a coefficient request has no row classification. Consequently
every classified coordinate is disjoint from coefficient
installation, and `untouched` identifies the reference reply
there with the ordinary reply. This statement also holds at
classified leaf coordinates, although the quarter shift need
not preserve those coordinates.

For the actual reader domain, composing the two identities gives

```lean
theorem shift_paidCell_eq_reference (u : Snapshot (domain a Q) coin)
    (seed : SeedWords) (j : PaidCell (domain a Q) p l) :
    shift a Q seed u.posteriorOrdinary j.val =
      u.reference (bank a Q) j.val.val
```

In particular, use `matches_seenMap` for a physical upper
record at hash `H` and query list `qs`. That record matches the
actual shifted block exactly when the reference and `H) agree at
each visited coordinate. This reduction removes both the seed
transport and the coefficient installation from the upper-record
matching obligation. It still requires the physical gated
trace to read the reference replies on its observed support.
