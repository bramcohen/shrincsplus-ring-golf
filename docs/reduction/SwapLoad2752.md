# Load tree joins on int3

Use the stage proofs in bdf7700cb. The first checkpoint covers
loads 15, 16, 19, 20 and 21 (46 files). Keep the 16 files for
17 and 18 at their later position in the rebuild order. Both
checkpoints have the same argument. Their direct imports and
transitive source dependencies match the supplier at d567274d44.

In Alias29.Integer.Recover.Load15 the first quarter has type

```lean
theorem q1LL : Tree.test a1 t1.left.left = true
```

Use the existing rule

```lean
theorem Tree.join (f : Nat → Nat) (t : Tree)
    (hl : t.left.test f = true) (hr : t.right.test f = true) : t.test f = true
```

A leaf is its own left child. For a split node both children
pass, so their Boolean conjunction is true. Induct on the number
of remaining joins. Zero joins means the given test itself.
At depth d+1, partition paths by their initial direction.
Apply the depth d assertion separately to each child and join.
Thus each quarter needs sixteen kernel decisions after four
joins, even when a leaf occurs early. The four quarter proofs
combine by three more joins into the whole stage, for example

```lean
theorem q2 : Tree.test a2 t2 = true
```

The same substitution works at stages 1 through 8. In loads
15 and 21 the unchanged Stage1 files still define q1L and q1R
from quarters. All 278 retained headers across the two groups
match their originals. The 6828 removed declarations consist of
224 quarters times 30 strict descendants plus two half proofs
for each of 54 unsplit stage files. Scanning all external reverse
dependencies, including generated sources, finds only the two
Stage1 files using directional q names. Both supply their own
half proofs. Recheck the seven unchanged Join callers in their
respective checkpoint builds.

## Isolated S07 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Uniform2754Load15Stage1LL group.
The reference change is be76fff1f. Keep unrelated suppliers at
the parent revision. Probe the 7 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
