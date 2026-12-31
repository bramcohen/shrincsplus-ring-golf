# Substituting checked batch values into the projected cache

Use the 50e11beb7 packaging branch, the 61 unmarked Eval modules
and CacheBatch2752 at 4154bdc79 and Alias29CachedRows at d1d43930d.
Keep the 81 MEval modules unchanged. The trial combines the formerly
separate evaluator and certified-tree assumptions in ShortPrice2752.

In Alias29.FastRows keep the original interfaces

```lean
theorem validRows : known.valid
theorem readRows (q : Query) : known.read q = q.compute
```

A conjunction of length n is right-associated. Projection i, starting
at zero, takes i second projections followed by a first projection
unless i is the last. This follows by induction on i, stripping the
first conjunct in the successor case. At each projection the retained
left side fixes all six arguments. A changed unmarked right side v
changes the inferred value of ofGrid to v and supplies exactly its
equality proof. Neither the marked flag nor the six arguments depend
on v. Thus every entry has the original query, and in particular the
same index. The firstIndex of a fork depends only on its left child.
Induction up the fixed halves therefore gives unchanged cuts even
though the values are new expressions. Validity follows from the
projected equalities and branch. Cache.correct then gives readRows
also on a miss. The original independent kernel comparisons against
code are required for all batch values.

Run python3 -I -B docs/reduction/scripts/CacheOverlay2752.py. It
checks all 978 references in order, with multiplicity one, the 396
code and 582 markValue left sides, and the common Cache, FastRows and
marked sources. The 48611 B in ShortPrice are exactly the 61 unmarked
files. The 70412 raw B of marked files are common to both branches
and do not enter this difference. No new saving. Charge any extra
print commands at their actual source length. The alphabet audit on
the original literal branch remains separate from this exercise.
