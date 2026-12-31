# Generating the records for the Front bucket fold

Extend [FrontBuckets](FrontBuckets2752.md) at 5fe039b4e using
InteriorBandSieveProfileA. No ShortData, SetsData, ColData or ColGroups
is needed to specify the entire contribution extraRef. This leaves
mainH unchanged. It does not remove any separate consumer of those
tables until the numerical proof is redirected.

Use the following definitions in Uniform2752FrontBuckets, opening
the existing Chains, ProfileA and reference namespaces.

```lean
def candidates : List (List Nat) :=
  ((chainsA arcsL MAXM 0 0 false 0).filter fun p =>
    decide (gapA arcsL 0 p ≤ MAXG)).filter fun p =>
      !(p.length == 3 && gapA arcsL 0 p == 0)

def emit (p : List Nat) : List (BinKey × Profile) :=
  (deleteA arcsL p).map fun r =>
    ((r.1, r.2.1, r.2.2, colOfA arcsL p, feeOfA arcsL p), profileA arcsL p)

def stream (col : Nat) :=
  (candidates.filter fun p => colOfA arcsL p == col).flatMap emit

theorem stream_eq (col : Nat) : stream col = entriesAt col

def rawG (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P : List Profile) :=
  if k.2.1.length == i then
    (if i ≤ h then k.2.2.2.2 * k.2.2.1 *
      (mxOf q r i (P.map fun x =>
        (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))).getD (h-i) 0 else 0)
  else 0

theorem extra_stream (p : Nat → BinKey → Bool) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      splitSum p (rawG q r caps i h) n (stream col)
```

First rewrite entries by shortSets_eq, gap_eq and the four ProfileA
identities at arcs, then arcs_eq. This gives candidates.flatMap emit.
The output column is constant throughout emit p. Induction on the
deletion list proves that filtering this output by column returns
either the entire list or the empty list according to the test on p.
Induction on candidates using filter_append now moves that test ahead
of profile construction and deletion. Order and multiplicity agree.
The costly image function can now be computed only for the selected
column. Use mxOf_congr with mem_dedup to remove the remaining menu
deduplication inside G. This proves equality of G and rawG by
extensionality. Substitute both equalities in extra_buckets.

The two omitted deduplication passes concern profiles and menu
triples. The distinct-key pass remains mandatory. A duplicate key
would charge a second copy of its maximum. All transformations are
exact at each coordinate, giving zero additional μG.
