# L.3.1 quoted slice assembly audit

**SOUND as a conditional reducer** at
`7b82f55c1e6190abb8142a6e12f4c15c92111559`.
The module is `Uniform2752InteriorQuotedAssembly` and the
exact theorem is
`Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.QuotedSpec.toSlices`.
It takes a supported trace of the source family and a
`QuotedSpec S c u g w B`. It gives a nonempty `Slices` package
for the same trace and program, with key
`Finset (Fin q) × Offsets`.

A fiber is indexed by a code z, an initial set of the
specified cardinality and an offset vector. The branch
test is the existence of a source term with the prescribed
code and pair and nonzero mass. Its negation makes each
bucket-ticket summand of the same `splitDraw` zero, since
membership in the sum's filters supplies exactly such a
witness. This branch uses the zero draw model at cost zero.
The upper cost bound is nonnegative by the guard rate,
the count in `guardCost`, and the nonnegative string
weights. There is no reliance on a positive total mass
or on cancellation.

On the other branch, the `fiber` field supplies a
`FiberSliceSpec` for that exact draw and bound. It includes
the finite model and histories, a pointwise draw cover,
each admitted tape price, the model hypotheses, and the
local geometry inputs. `sweepGeometryOfSites` assembles the
geometry from the supplied sweep rank, injective tags, last
links and site specifications. `pricedSlice` produces the
slice at the cost `common * M.total I b`. The `priceLe`
field is precisely the comparison with the required bound.
Case analysis thus constructs the universal fiber-price
field of `Quoted`. The source's `sourceSlices` theorem
finishes from the same supported trace and that `Quoted`
record.

No other checklist leaf appears in the reduction as a
named argument. The empty recorded premise list therefore
describes the conditional theorem only. The physical
`SourceCheck.slices` obligation still needs this
`QuotedSpec` on every supported trace, with its string
law, row weights and common code, and real prices for
each nonzero fiber. The generic sorted-string and geometry
constructions do not close those inputs across the 75
source pairs. To feed `SourceCheck.slices` as currently
typed, use `qs.toQuoted` with the chosen family of finite
types B. Its bound proof subsequently calls `sourceSlices`.

Census 6.2.2.5 and 6.2.2.5.4. Source inspection only.
No VM or axiom result is claimed. Certified value and
Lean source deltas are zero.
