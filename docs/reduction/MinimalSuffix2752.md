# Share the transition sum over every prior end

Keep the original tab_ok checks against rootTri. The change is to the
supplier of MinimalReplay2752 alone. Use the existing Minimal namespace.

```lean
theorem prior_gate (l p : Nat) (u : Bool) (j : Nat) :
    ok l p u j = true ↔ ok l 0 u j = true ∧ p ≤ lo j
private def suffixValues (z : Nat) (later : List (List Tab))
    (l : Nat) (u : Bool) : Array Tri
private def suffixStates (z : Nat) (later : List (List Tab)) (j : Nat) : List Tab
private def suffixTabs (z : Nat) : Nat → List (List Tab)
def replayMinimal (z : Nat) : List (List (Nat × Nat))
```

Only the test max(loOf1 l,p) < lo j + 1 mentions p. The maximum is
below this successor exactly when each argument is at most lo j.
Setting p to zero removes only the second comparison. All other
tests, the shifted child value and the stopping term are independent
of p. In particular the child uses childPrior l even when p is zero.

Fix the suffix tables, last index l and flag u. At each a from zero
through 128 collect the sum B(a) of the shifted child triples from
arcs j passing ok l 0 u j and having lo j = a. Each contribution goes
to exactly one bucket, including when several arcs share a start.
The arc bounds ensure no contribution lies outside the array. Before
descending through a, the accumulator is the stopping triple plus all
B(t) for t > a. This holds initially at 128. Adding B(a) makes it
the sum for t ≥ a and establishes the next invariant. By prior_gate
and commutativity of addition in each component, the value stored
at a now equals val z later l a u. This includes empty buckets.

At arc j all requested p are 0 or hi k + 1 for hi k < hi j ≤ 128,
so the reads are in bounds. Compute both flag arrays once and emit
the same list as states in the original order, including repeated
priors. Induction on suffix length gives equality with tabsFrom,
since the next states see the same suffix in both constructions.
Keep the firstRoot fold unchanged. This change neither assumes nor
requires equality of two witnesses based only on their list lengths.

Run python3 -I -B docs/reduction/scripts/MinimalSuffix2752.py. It
compares all 147 packed outputs with the original recurrence.
Per last age the number of eligible shifted contributions before
the root falls from 83401 including duplicate priors to 4223, plus
69 × 2 × 129 bucket additions. This counts operations, not runtime.
