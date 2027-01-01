# Prove rank group checks at the point of use

Keep each of the 21 statements accK unchanged. For instance the short
one-role slice has the following statement.

```lean
theorem accK_1_1 : checkFromAcc 1 1 0 7 (finishD 1 0 (SK_1_1.getD 7 default).1) = true
```

Rewrite checkFromAcc_eq_groups, then the exact literal groupList equality
from the original proof. Unfold List.all_cons and List.all_nil and use
Bool.and_true and Bool.and_eq_true. For a nonempty list of length n
this gives the right-associated conjunction of the n group checks.
By induction on n, a tuple of n holes gives precisely one goal per
group. For n = 1 use the goal itself. At n+1 the first projection
is the head check and the second projection supplies the remaining n.
All lists here have at least five entries. Run decide +kernel on each
goal separately. This leaves the store bounds and shape checks in place.

This replaces the grpK declarations, which have no uses outside the
local tuple in this tree. Check the literal order against those names
before removing them. Keep the exported accumulator, store and slice
names. Recheck downstream dependencies before using the transformation
on other revisions. This may place more work within a single declaration.
A memory or timing improvement does not follow from the size reduction.

## Combined source measurement

Run `python3 -I -B docs/reduction/scripts/ProductGroups2752.py` on
cee444f0a with both this script and ProductSegments2752.py present.
Optionally supply a fresh output directory. This incorporates the
[positive runs](ProductSegments2752.md) first. The report has 23 lines
and SHA256 `5054865038b62ecd1064075a35c42b102f25e0302105d473027a2f97a8a321dd`.
The 81 replacement files have SHA256
`6d2bf3218c5c7a32ea3f02cca30621ce8a91639f784724658b54a5dd83a51551`
using the sorted NUL-separated convention from ProductSegments.

There are **253** literal goals in the 21 slices, including checks
for groups with no stored edges. Counting only 234 nonempty edge
groups would understate this work. The assembly source goes from
123,452 to 64,804 B including the change to run composition.
Together with the folds this saves 171,224 raw B before the helper.

For the [planning scenario](ProductStatus2752.md), replace the helper
subtotal of 64,911 by 94,641 B including the pilots. Subtract the
118,504 B and 83,139 B planned charges for the positive folds and all
assemblies and add 63,392 B and 64,804 B of raw replacements. This gives
2,031,433 B, still 319,593 B over Product. Including 845,345 B for
[retained supply](RetainedSupply2752.md) gives 2,876,778 B or 129,441 B
of headroom if the allocations can be pooled. This still assumes the
cell instantiations fit and the generated replacements pass the kernel.
