# Eight Diff tables on int3

Take Alias29Diff0 through Alias29Diff7 and SearchDiffProposal2752
from 02751b106. The sole direct client is Alias29Fees. All eight
transitive project dependencies match the supplier. The 91 theorem
statements stay fixed. For example T0 supplies

```lean
theorem lev1 : lev 18446798701602677395 0 10 tips tips v1 = true ∧
    92 < (full 200 v1).length
```

so the caller still builds

```lean
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=10) rfl rfl lev1
```

Induct over the node order. At a tip use the original Bound.tip.
At a node, keep the two parent bounds in their original order.
The level test and the length inequality are both certified by
kernel decision on the proposed list. Thus the same Bound.node
application works regardless of how the list was found. Continue
through each root and recheck the fee inequalities. In particular
do not infer correctness from agreement of list lengths.

For the separate regeneration check, the inputs pinned at e5218de4e
are identical to d567274d44 in all eight files. Starting from
the tips, compare each proposed list with its old decoded list
before expanding it for the next level. The two parents at grid
index i have indices i-i/2 and i/2, alternating left and right
increments. Preserve their order in rounded products. The first
80 entries on each seeded level use ten complete width groups.
All 75 levels matched, including 1600 seeds among 34945 entries.
The generator reproduced every supplier file. SHA-256 over the
sorted filename, NUL, contents, NUL sequence is
a890b97af99e4a1230012bd180ce86f7617c544ec238b8ca21ac6a788031f844.

## Isolated S09 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Alias29Diff0 group.
The reference change is 6837703e6. Keep unrelated suppliers at
the parent revision. Probe the 10 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
