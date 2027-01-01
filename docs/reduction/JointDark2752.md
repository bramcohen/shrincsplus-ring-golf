# Empty guard cells cannot hold mass

In Joint.History the exact claims are

```lean
theorem orderPositive (S : Source k q) {x : Desc k q} {a : Bucket q} {r : Ticket}
    (nz : S.family.mass x a r ≠ 0) :
    0 < orderedCount (finalState (trace c x)).2.2.1.val (pairOf (offsets k) x a r).2.2

theorem noDark (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ)
    (pos : ∀ f, 0 < g f) : DarkOK S c u g
```

For each ticket take its actual directions at 44 and 45 and the rank
equivalence inverse used by Event.last, giving a Column. Its realization
at endPos is the actual terminal. By PhysicalRanks.suppliesAdd the four
bits of the mask are unchanged under a common translation. Translate
the target from zero to its actual position. Center helpers then have
centerMask, and each selected helper has outerMask at its declared
offset by Source.supportedOffset.

The terminal center count equals the length of the center list by
support_fields, trace_vertex and measured. Construct a tuple of columns
of this length by induction on that list. Its orTuple is exactly the
initial union, since both recursions start at zero and prepend by OR.
Map each selected helper in guardPerm order to the pair of offset and
actual column. By induction on the list the score is unchanged because
the corresponding masks agree at every member. Source.paidOrder and
guardGrowth give score one. This supplies one summand of orderedCount
at the very offset vector used by pairOf. Bound each nested sum below
by its indicated nonnegative summand.

With positive guard prices this forces allowance > 0 at such a cell,
since 16*2^k-1 ≥ 15 and the denominator is positive. Thus in a
zero-allowance cell any nonzero member would contradict orderPositive
after rewriting its trace and pair. All summands of pairDraw vanish
and so does its normalized average. This discharges DarkOK without
enumerating the offset words or assuming all guard cells are inhabited.
