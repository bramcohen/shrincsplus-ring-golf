# Recovering all eight labels from an owner menu fill

The actual fill in MenuChainSpec2752 saves two triples at ptr and
ptr+24. It does not save eight triples. Use the input pair in the
Loaded witness and the hash of the execution to recover the others.
In the A5.Cache namespace define a Fill with header H, base B, nonce n,
and triples X,Y. Its start is absorb q H (pairTag B n) X Y. Its node
at degree d is (walk q H B d 7 start).2. The wire label is the low
bit of the high word followed by the middle and low words, 129 bits.

For any descending walk from x with r remaining steps, prove

```lean
theorem walk_zero :
    (walk q H B 0 r x).2 = (walk q H B d r x).1
theorem walk_next (lt : d < r) :
    (walk q H B d r x).2 =
      absorb q H (serial B d) (walk q H B (d+1) r x).2 zero
theorem walk_top : (walk q H B r r x).2 = x
```

Induct on r for zero and next, generalizing x. Zero follows the recursive
call since 0 never equals r+1. For next, when d=r in a walk of length
r+1 the higher node is the input and the lower node is the first
absorption by walk_top. Otherwise both projections descend one step
and the induction hypothesis applies. The top equation is immediate
from the saved-degree test. Substitution of the two input loads into
spec now gives the actual load at ptr as node 0 and the actual load at
ptr+24 as node d, using walk_zero for the former. This applies to
History.quarterRead and History.halfRead. In the latter the two child
pointers are retained in the same machine state, and their triples are
the degree-zero nodes of the two corresponding quarter fills.

For locality, let input 7 be the pair query and input d for d < 7
the unary query on node (d+1). If q and g agree at input q d for each
d ≤ 7, the two node families agree at all d ≤ 7. Induct on 7−d.
At 7 use walk_top and agreement at the pair. At the predecessor use
walk_next, replace the higher node by the induction hypothesis, and
apply agreement at the original unary query. This uses the eight
original requests, with no agreement hypothesis on unexamined cells.
It does not assert that arbitrary changes of the hash preserve the
set of live slots or the selected pointer.
