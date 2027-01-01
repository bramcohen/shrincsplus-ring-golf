# Witnesses for the retained owner rows

Work in Verifier.Reference.Selected with SignLogLinkedRows2752. The row
equations themselves are total, including on arbitrary signatures.

```lean
theorem rowsExist (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) :
    ∃ A M : Table, Rows h a w A M
```

First fix a header, base and any last node x at lane n. There is R with
StepsAt h hd b n R and R n = x. For zero use the constant function. For
n+1 recurse with last node decode (h (query hd (tag b n) x)) 131 at n.
Update only lane n+1 to x. For j < n both j and j+1 are unchanged and
the remaining equation at j = n is precisely the old last-node equation.

Choose mate rows independently for every i by this lemma with the mark
at value a i as last node. Build the own table with the following invariant
for k ≤ 45. Row 45 satisfies both guard equations and every i with
k ≤ i < 45 satisfies both own equations, using the final mate table.
Start at 45 with the guard query decoded at the conditional radix as last
node at value a 46 + 12. For the step from k+1 to k use the current
rowPair at k+1 to form the request, decode its answer at 131, and use
the lane lemma with this last node at rowCap k. Update only row k.
The old equations read only i and i+1 above k, and the guard reads
only 45. The new request also reads only k+1. Thus the update preserves
each needed expression. Induct on 45-k to reach zero.

## Interface with the cache proof

For any retained r, the agreed conclusion of OwnerView.rowsStart is
equivalent to the single equation

```lean
PathMerge.parent (Verifier.RootWords.answer r.a r.wire x.h) = r.nodes 0 0
```

using the namespace of RootWords in SignLogLinkedRows2752. Indeed use
Rows.first with rowFit, then compose with the proposed ownerStart. In the
reverse direction take rowsExist and compose the symmetry of Rows.first
with the displayed equation. By definition the right hand side is the
packed selected tip. OwnerView.tipSite identifies it with the parent of
the menu reply. The remaining physical obligation is to identify that
parent with the verifier result on the retained wire. Totality of Rows
alone says nothing about this equality.
