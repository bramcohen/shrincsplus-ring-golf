# Product bank and rank basis on int3

Apply EBankDefs and RankCertDefs together from 2e6db970a above
4765749ac. ProductBasis owns the common definitions. Installing
it beside the old RankCertDefs would introduce duplicate names.
All 43 old rank definitions occur with whitespace-normalized identical
bodies across the split. Both replaced files declare no theorems.
Only the old EBankDefs refers to sharedRawRankGroup in src.

The unchanged SharedEBank interface includes

```lean
theorem sharedEBank_eq : sharedEBank = buildSharedRankGroupBank
theorem eSub_eq_0 : eSub_0 = EdgeBank.build sharedRankGroupLeaf 3 0 128
```

Both equalities hold by unfolding. The first has checked proposed
on each side. Each of the 128 subtree equations uses the same leaf
limit proposed, depth 3, residue 0 through 127 and stride 128.
Retain the existing proofs including the seven binary splits.

The supplier's local invariant is

```lean
theorem exit_ok (B : EdgeBank) (sh role k m : Nat)
    (hr : role < 3) (hk : k ≤ 8) (hm : m ≤ 4)
    (e : CompactEdge) (he : e ∈ (checked B).get (groupIdx sh role k m)) :
    e.a+e.b ≤ k+m
```

For i = groupIdx sh role k m the compact shape index is below
five, so i < 675 < 1024. Division recovers i/5%9 = k and i%5 = m.
By induction on depth, reading index i below 2^d in a bank built
from f at base b and stride s gives f (b+i*s). The two parity
branches halve i and double s, adding s to b in the odd branch.
At depth ten with base zero and stride one this reads limit B i.
Filter membership yields the claimed inequality.

This bound alone cannot identify a bank. Even an empty list at
every leaf satisfies it. Keep the downstream certificate checks
against the replacement data and require a fresh root build before
crediting the route. Charge ProductSupport, ProductEdges and
ProductBasis once each.

## Isolated 06 comparison

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as the parent for
this comparison. The earlier stack above supplies the argument
only. Carry this supplier group and its lakefile entries alone.
Take the two replacement definition files and three shared
modules from 52888222a together. Preserve all caller statements
by leaving caller files unchanged and checking each old definition
in the rank module against the new import closure. Exercise the 24 roots that reach
the bank or the rank basis.
