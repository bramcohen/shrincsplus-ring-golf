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
