# T12. Project the first half certificate to the old quarters

Use 2ca184d20 and the prefixTest lemma of LoadPrefix2752
at 5ea78dac2. Both Load17 and Load18 keep stage one in a single
module. Share a half certificate there. The following statement in
Alias29.Integer.Recover is independent of all cost parameters.

```lean
theorem children (f : Nat → Nat) (t : Tree)
    (h : Tree.test f t = true) :
    Tree.test f t.left = true ∧ Tree.test f t.right = true := by
  cases t with
  | leaf k v => exact ⟨h,h⟩
  | split p a b => exact Bool.and_eq_true.mp h
```

For a leaf both projections are the leaf. For a split the test
reduces to the conjunction of the child tests, regardless of the
pivot. The split proof can also use simp only [Tree.test,
Bool.and_eq_true] at h followed by exact h. In Load17 use

```lean
theorem firstHalf : Tree.test a1 t1.left = true :=
  prefixTest (q := 17) (d := 1) (by decide) a1 A1
    Alias29.Integer.Alias29Check17.s1 t1.left (by decide +kernel)
theorem q1LL : Tree.test a1 t1.left.left = true :=
  (children a1 t1.left firstHalf).1
theorem q1LR : Tree.test a1 t1.left.right = true :=
  (children a1 t1.left firstHalf).2
```

For Load18 substitute 18 in both places. The hypothesis A1
already occurs in the corresponding Load A. Both legacy B and C
are reachable on every affected root. Neither imports the Load
chain. Obtain A2 and A3 by moving the same two blocks of the Join
proof to Stage2 and Stage3 as in LoadPrefix2752. Thus there is
no reliance on a phase equality that itself uses the current test.

For completeness the initial ranges of lengths 2926, 1716 and
1001 follow by summing 1001, 715, 495 and 330 according to the
allowed tag patterns. Date one allows the first four patterns,
date two the first two and date three only the first pattern.
The sorted pivots give exact reads on those ranges. The new
quarter and stage results use the original Tree.test types.

| Stage | Checked old reads | Remaining depth-six decisions | Total |
|---:|---|---:|---:|
| 1 | L, RLLL, RLLRLL | 27 | 30 |
| 2 | LL, LRLL, LRLRL | 42 | 45 |
| 3 | LLL, LLRL | 52 | 54 |

Across both loads 142 of 1024 recurrence decisions become 16
read decisions. The covered leaf intervals are [0,2867), [0,1705)
and [0,930) for each load. The unselected 882 recurrence checks
stay unchanged. If firstHalf exceeds a resource limit, retain
the two quarter checks in its place. This adds one decision per
load without changing the covered keys.

## CPU sensitivity

Use the two loads' frozen TR7 body measurements. The first three
dates cost 815.12, 691.96 and 714.47 CPU s out of 5651.67 for all
eight. Multiplying by the three selected fractions of 4961 gives
471.06, 237.81 and 133.94 CPU s. If the new reads cost a fraction
r of these old checks and all other costs stay fixed, the saving
is 842.81*(1-r) CPU s, about 421.41 at r = 1/2. This can be zero
or negative. The 5712.98 CPU s from the broader matched-source
archive uses a different sample. The reduction in proof count does
not determine timing. Keep verified credit at zero until paired
elaboration and replay observations are available.
