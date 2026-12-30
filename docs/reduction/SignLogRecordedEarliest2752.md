# Recovering paid scan indices from the returned failure history

Work in Alias29.U2752.SignerLog.CapIssue.Recorded, with the notation
of SignLogRecordedWriter2752. Histories and ledgers are newest first.
Keep z, h and the digest mark fixed. I claim the following two facts,
where Trace and Ledger use any VisitProgram V.

```lean
theorem Ledger.first (d : Ledger z h tag V i j fs L)
    (trace : Trace z h tag V i j fs) {e : Nat × Place × Stage}
    (entry : e ∈ L) {u : Nat} (hit : pick tag (answer z h u) = some e.2.1) :
    e.1 ≤ u

theorem Ledger.unique (d : Ledger z h tag V i j fs L)
    (trace : Trace z h tag V i j fs) {M : Records}
    (other : Ledger z h tag V i j fs M) : L = M
```

Together with Trace.ledger this identifies exactly one list, including
the indices omitted from fs. The minimum in Ledger.first is taken over
all raw picks of this place, even ones filtered out by selectPhys.
This is stronger than saying that a charged ticket is the first ticket
on which that particular callback returned its particular failure.

## A one-sided invariant

Trace implies the following, by induction on start, skip and retry.

```lean
fs.Pairwise fun later prior => ¬ addrEq prior.2 later.1 prior.1
```

The empty list satisfies this, skip keeps it and retry uses the negative
exclusion from selectPhys_some against each older entry before prepending
the pair. In particular this argument needs no replay theorem comparing
the failures of two callbacks. The order of the arguments matters.

Since L.map Prod.snd = fs, and L is strictly decreasing by index, for
any e and d' in L with d'.1 < e.1 we have

```lean
¬ addrEq d'.2.2 e.2.1 d'.2.1
```

Indeed induct on L. If e is the head, d' must be in the tail, and the
head clause of Pairwise on the mapped list applies. If e is in the tail,
d' cannot be the head by strict decrease. Recur in the tail.

## Why every admissible list has the earliest index

Fix e in L and suppose u < e.1 picks p = e.2.1. Because e.1 < i, the
past condition applies at u. Instantiate it with Ledger.plan using
the constantly false retention map. Its failure predicate at v,f is
exactly membership of (v,q,f) in L for some q. Thus Scan.Missed at u
has only the following possibilities.

* A paid stage at u yields a member d' of L at u. Its place equals p
  by d.source and uniqueness of the raw pick. The reflexive address
  relation at that stage contradicts the one-sided invariant.
* A payment at v < u with a matching address yields a member d' at v.
  Again the place of d' is the one in the witness by d.source. Equality
  of its Plan.address with that of p implies membership of p, since p
  belongs to its own address set. This contradicts the same invariant.

Thus e.1 ≤ u. No assumption is made on which places are retained by
the real scan. The empty retention map merely instantiates the universally
quantified condition on Ledger.

Finally two such lists map to the same fs. At matching heads the places
and stages agree. Each head's index picks this common place by source,
so the two minimum properties give equality of indices by antisymmetry.
Induct on the lists, restricting source and the minimum properties to
the tails. Do not assume the tails themselves are ledgers at i.

For the selected place p outside excluded fs the same Missed argument
at any u < i would give an entry excluding p. Consequently the selected
index is also the least raw pick of its place. This does not assert that
an arbitrary raw pick is paid or that every stage has the same address
relation.
