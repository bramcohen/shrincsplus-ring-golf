# The HT3 coefficient group's leaf calls

After the group PRF, define leafCalls h f k co by zero = [] and

    leafCalls h f (k+1) co =
      calls h (Top.leafMarks f co) ++ leafCalls h (f+1) k co.

For a physical Part .sign h seed g s u t the goal is

```lean
CallTrace .sign h u t (LeafAll.groupSteps .sign g)
  (leafCalls h (12*g) (LeafMark.size g)
    (coefsOf (LeafAll.digits g) (number h seed g)))
```

1. Induct on Via at arbitrary d and count with d+count = 22 and
   Inputs and Ends at the current state. For endAt the zero-length run
   and Top.chains with count zero both have [] calls. At next, prepend
   setupRun to chainTrace of SignLogA5ChainTrace2752, instantiated by
   Inputs.context and Inputs.initial. For the continuation take Inputs.next
   and extend Ends by the endpoint of from_table. The endpoint is exactly
   getLastD of the chain result at h. The two bind equations for Top.chains
   now give the concatenation and its pure tail. The lengths sum to
   chainSteps since the setup summand is 22+46·digits and Fold.total
   unfolds once. Start with d = 0 and an empty endpoint list.
2. Use the entry and dispatch construction of HT3Marks.run with this
   same Via witness. Both outer Steps are ordinary. Concatenate their
   empty traces with the central chain trace, simplifying append_nil.
   The run goes to the state chosen by HT3Marks.run by uniqueness for
   Retained.Trace at leafSteps. Thus its Outcome can advance the input
   table. A call-list equality alone would not imply this state identity.
3. For j+n+1 = size g induct on n. The last dispatch contributes the
   extra term of ordinarySteps·(n+1)+extra g. On a nonfinal leaf the cost
   is ordinarySteps, the successor leaf has index 12g+j+1 and Table.next
   preserves X. Compose both the retained traces and the CallTrace
   witnesses across this cut. No injectivity of the stored triple is
   needed.
4. At j = 0 prepend the ordinary coefficient conversion using converted.
   The resulting length is groupSteps. Use uniqueness with the leaves
   field of the Part at that same length. This identifies the endpoint
   and fixes X to joinAns of the actual PRF answers. This projection starts
   immediately after the PRF calls, whose trace is a separate obligation.
