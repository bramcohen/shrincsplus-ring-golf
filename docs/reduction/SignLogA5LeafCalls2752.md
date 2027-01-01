# Ordered calls of the complete HT3 leaf builder

For the signer the strengthened statement is

```lean
theorem builderCalls (q : LeafAll.Returned .sign h (seed128 sk) s t) :
  CallTrace .sign h s t (LeafAll.treeSteps .sign) (calls h (Top.leaves sk))
```

Only the weak memory and control projections of Returned are used.
The ordered trace comes from its exact prologue and Groups witnesses.

1. Induct on ExecSim, following h in the query_bind case. The actual
   and ideal call lists agree, since the head is the same query and
   both continue on the same response. Close an exact SimRun at its
   step count with pure continuation. SimRun's postcondition forces
   zero fuel, so execute is pure there. Apply this lemma to run_group
   at prf_at .sign with the ready, bound and key of the physical Part.
   This gives exactly the calls of TreeLeaf.queries. They agree with
   coefsM because the final conversion is pure. Rewrite the list of
   CallTrace.of_run q.prf and concatenate afterPrf.
2. For a leaf index i with i % 12 ≠ 0 and i % 12 + k ≤ 12, the calls
   of Top.walk sk (k+n) i co are leafCalls h i k co followed by the
   calls of Top.walk sk n (i+k) co. Induct on k. At positive k,
   refresh is pure. After one leaf, either no leaves remain in the
   fragment or the new offset is again nonzero, so the induction
   applies. Formulate nonzero only when k > 0 to include the boundary.
3. Start a group at 12g where g < 35. Unfold the first walk step.
   Refresh asks the PRF list of step 1 and delivers HT3Coeff.coefs h sk g
   by HT3Coeff.ideal. Use step 2 at 12g+1 with k = size g − 1.
   Thus a walk of size g + n leaves splits into the Part list followed
   by the n-leaf walk at 12g + size g with the refreshed coefficients.
4. Induct on Groups with arbitrary incoming coefficients. Carry the
   calls of the walk of 412−12g leaves at 12g over the length
   Fold.total (partSteps .sign) g (35−g). At g = 34 the size is 4 and
   the residual walk is pure. At g < 34 it is 12, so the induction at
   g+1 starts at exactly the next index and accepts the refreshed
   coefficients. Append the two CallTraces at the same physical state.
   Finally prepend the seven ordinary prologue steps, use tree_prices
   and specialize to g = 0 and the empty initial coefficients.
