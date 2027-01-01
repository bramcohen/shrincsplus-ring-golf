# L.3.1 quoted slice assembly audit

**Verdict SOUND for the conditional reducer at
`7b82f55c1e6190abb8142a6e12f4c15c92111559`.**
I checked `Uniform2752InteriorQuotedAssembly.QuotedSpec.toSlices`
and the two local constructors by source inspection.

The nonzero case of `QuotedSpec.toQuoted` fixes the string code
z and pair `(initial,o)` on the same supported source trace.
Its tested witness is a source member with that code, exactly
that pair and nonzero mass at a bucket and ticket. Given this
witness, `qs.fiber` supplies the slice specification for precisely
this `splitDraw` and price bound. The specified cover is
pointwise in the original bucket and ticket. Each local draw
has its stated tape price. The named geometry constructor
receives the same model, history family, ordering, denominator,
links and live free-site specifications as the input.
These arguments give `pricedSlice` at the cost
`common * M.total I b`. The inequality to the required price
is the supplied `priceLe`.

In the other case a term of `splitDraw` would give exactly
the excluded witness. Its filters already impose code equality,
pair equality and nonzero mass on source members. Thus the draw
is pointwise zero and `TokenSlice.of_splitDraw_empty` constructs
a zero-cost slice. Zero is below the required price: the first
factor is a power of a natural cast, the guard factor is
nonnegative from `posGuard` and the ordered count, and every
string-law factor is nonnegative. There is no need for a history
or sweep witness in that case.

The resulting `Quoted` preserves the same laws, fit and code.
`sourceSlices` uses the given trace support and the source
bounds to return a `Nonempty (Slices ...)` at the same program,
trace and pair index. This leaves every nonzero fiber's
`FiberSliceSpec` to the caller. In particular `SourceCheck.slices`
requires a quoted witness at each supported trace for the
appropriate source and case. The reducer supplies neither
these inputs across the 75 pairs nor the other source-check
fields used by the numerical ledger.

The three audited declarations have axiom print commands.
No VM or axiom report was obtained during this audit.
