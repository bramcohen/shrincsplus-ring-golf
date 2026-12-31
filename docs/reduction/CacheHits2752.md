# A bounded hit witness for checked cache rows

Cache.correct alone gives no hit guarantee. A single entry for key 0
at its computed value is valid. Reading key 1 gives the correct answer
by fallback without visiting an entry for key 1. Even length 978 would
allow repeated keys. Keep the external ordered comparison from
CheckedSlices2752 as the independent statement of the desired domain.

In Alias29.FastRows use an audit module outside the priced route.

```lean
def probe : Cache → Nat → Query → Option Int
theorem probe_read (t : Cache) (n : Nat) (q : Query) (v : Int)
    (h : probe t n q = some v) : t.read q = v
def hit (x : Slices.Row) : Bool :=
  decide (probe known 11 (Slices.key x.1) = some (x.2 : Int))
theorem all_hits : Slices.rows.all hit = true
theorem hit_row (x : Slices.Row) (hx : x ∈ Slices.rows) :
    probe known 11 (Slices.key x.1) = some (x.2 : Int)
```

At a leaf return the stored value exactly when the full query matches,
else none, regardless of remaining fuel. At a fork return none when
fuel is zero. Otherwise follow the same index comparison as read with
one less fuel. No branch computes a missing value. Induct on the tree
with fuel generalized. At a leaf the failed comparison contradicts
success. In the successful case injectivity of some identifies the
stored value. At a fork zero fuel contradicts success. For positive
fuel the induction hypothesis on the child selected by the comparison
gives the required equality. Applying List.all_eq_true and removing
decide gives hit_row from all_hits.

Run docs/reduction/scripts/CacheHits2752.py. Rebuilding the outer
tree from 228a314de and splitting each 24-entry tab at the midpoint,
the 978 distinct original keys in 4154bdc79 reach their matching
leaf after 9, 10 or 11 forks with multiplicities 184, 518 and 276.
The final tab has 18 entries. Thus a uniform bound of ten would fail.
The Lean audit checks values against the actual evaluated rows, while
the external comparison checks the intended keys. Neither bound
estimates kernel time.
