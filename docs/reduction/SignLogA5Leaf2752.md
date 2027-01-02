# Recovering the complete leaf list from its length

For two TracePrefix proofs from a common start, of instruction lengths
i and j and lists xs and ys of equal length, use the first proof at fuel
j and the second at i. Commutation gives xs ++ a = ys ++ b. Splitting at
the common list length proves xs = ys. This does not require equal
instruction lengths, equal end states or a stop at either endpoint.

In LowerLeaf use the following interface, where r is the actual link.

```lean
def Logged (l : Layer) (h : Hash) (r : Word) (s t : MachineState) (xs : List Query) : Prop :=
  Invariant l t ∧ ∃ i, Prefix SignerLog.image h (stop l) (relink r s) (relink r t) i ∧
    TracePrefix h (stop l) (relink r s) (relink r t) i xs

def Twin (l : Layer) (h : Hash) (a : Addr) (r z : Word)
    (s t v w : MachineState) (b : ℕ) : Prop :=
  ∃ xs : List Query, xs.length = b ∧ (∀ q ∈ xs, permitted a q) ∧
    Logged l h r s t xs ∧ Logged l h z v w xs

theorem Logged.complete (pre : Logged l h r s u xs) (inv : Invariant l s)
    (run : Exact h s t i c b) (len : xs.length = b) : Logged l h r s t xs

theorem resultQueries (a : Addr) (r z : Word)
    (q1 : ResultLeaf l h s t seed tree g j) (q2 : ResultLeaf l h v w seed tree g j)
    (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (loopCalls l)

theorem batchQueries (a : Addr) (r z : Word)
    (q1 : Batch l h seed tree g j s t) (q2 : Batch l h seed tree g j v w)
    (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (loopCalls l * (size l g - j))
```

For complete apply Invariant.both to the full run and use the list
argument above. This gives the actual instruction count on the completed
segment. Each chain starts with ordinary setup. The coefficient agreement
and matching evaluation point give equal accumulators. PacketExit clears
the pads, sets the header and frames the earlier endpoints and tree word.
Apply marksQueries and link both runs. Each list has length rounds l,
the full block count of Chain.run. Thus complete adds the terminal mark
and endpoint stores without reconstructing their instructions.

Induct over the remaining chains using chain_agree for the next input,
adding rounds l to the common length at each step. At leaf entry the five
instructions preserve the leaf and offset. The two coefficient arrays
agree by AtLeaf.values. No earlier endpoint exists at d = 0. The resulting
list has length loopCalls l, so complete applies again to ResultLeaf.run,
including the final triple export. Finally induct on the first Batch,
splitting the second at the same index. Their last-leaf tests agree
because the size depends only on l and g. Add the two lengths and
compose the two Logged witnesses on each side separately.
