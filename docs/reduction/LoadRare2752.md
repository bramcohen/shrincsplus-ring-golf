# A checked one-coordinate cache for the load recurrence

T07 and T12 in WritingPlan2752. Use the stage definitions on
2ca184d20. Test the first quarter of Load15 stage one in isolation.
The cost model below is a count of demands only.

In Alias29.Integer.Recover.fastStep, with u,q,j,U,F fixed, the
expensive part of busy is R k = rare u q j k U. The multiplier
2^(3*tx+2*ty+tz) must remain outside the cache. For example the
multiplier at (1,0,0) is eight times its value at (0,0,0).
Do not share the remainder of fastStep by k. Its polynomial and
successor addresses still depend on other coordinates.

## Contract

In a fresh namespace Load15.RarePilot define stepWith and atWith
from Recover.fastStep and fastAt by adding the first argument
R : Nat → Nat, replacing only the rare call by R k, and passing
R through the existing seven canon continuations. Then

```lean
def costs (u q j : Nat) (U : Nat → Nat) (k : Nat) := rare u q j k U

theorem checkedAt (u q j : Nat) (U F : Nat → Nat) (book : Tree)
    (h : Tree.test (costs u q j U) book = true) :
    atWith (Tree.read (costs u q j U) book) u q j U F =
      fastAt u q j U F
```

Tree.ok rewrites the first argument to costs u q j U. The result
is reflexive by unfolding. For completeness the induction for
Tree.ok fixes any input and considers the cache tree. On a leaf,
a key miss falls back to the original function and a hit uses
the checked equality. At a split, the two Boolean conjuncts give
the child hypotheses and the routing comparison selects a correct
answer. Even unsorted keys or a missing entry cannot change the
function. In particular the argument needs no domain restriction,
no proof of agreement of shapes and no estimate on omitted terms.

## First quarter

In Load15 the existing V0 proves v0 = uniform 16 15 0. Construct
eleven candidate values with eval% using this computable right
side under memo. The host data in v0 are noncomputable. Keep them
on the checking side. Form a right spine with leaf i on the left
and pivot i+1, ending in leaf 10. Check the eleven values against
the actual v0 by kernel reduction.

```lean
theorem bookOK : Tree.test (costs 16 15 10 (memo v0)) book = true
theorem same : accelerated = a1
theorem q1LL : Tree.test a1 t1.left.left = true
```

Here accelerated uses atWith with this checked read, u=16, q=15,
j=10, U=memo v0 and F=memo a0. Thus same follows from checkedAt
by unfolding uncached and firstWidth. Rewrite q1LL backwards with
same, then keep the four levels of Tree.join and all sixteen
terminal decisions. The pilot has no import of the old quarter.
Its conclusion is exactly the original proposition. Only a paired
build and replay can establish a time saving.

## Demand count

For j=3 through 10 the Recover keys loop over three binary tags
tz,ty,tx, then z from tz to 10, y from ty to 10-z, x from tx
to 10-z-y and k from 0 to 10-z-y-x, in that order. The resulting
4961 keys split at floor(length/2) recursively six times. Summing
the number of distinct k in each terminal block gives
133 + 116 + 122 + 111 = 482 per stage versus 11 across the tree.
For s=0 and n=q-k, rare has max(0,(n+1)(n+2)/2−28) unblocked
pairs with a+c ≥ 7. This follows by subtracting the 28 pairs of
total degree at most six from the triangle, clipping at zero.

Count each pair once per distinct k per terminal block on the
baseline and once per distinct k per stage with a shared check.
For the pilot this gives 7486 versus 480 pairs, charging all
eleven entries to the first quarter. For eight stages across
loads 15 through 21 it gives 2872072 versus 51800. These counts
exclude candidate generation, other terms, cache traversal and
kernel sharing across calls. The stage-one proposal uses only
the initial uniform function. Extending it to later stages needs
a cheap way to obtain the previous values without unfolding the
entire recurrence.
