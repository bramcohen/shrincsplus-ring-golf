# A common first-marker menu for the physical interior source

Scope RL-04, checked against bundle e `6ff971d0ad436e38544d93f4d1263a32c6ec6951`.

## Approach

Use `placement k` from `Uniform2752InteriorParamPlace` and work at the
type of `integrated`. A case-specific source can ask for a different
first-marker length on every ticket. The physical source asks once per
thinned arc set. Transport the existing case checks where the requests
agree after clipping.

## Estimate

The load domain has exactly 75 pairs, measured from the source
quantifier with three values of `k` and natural loads 4 through 28.
`onTape` has one menu-dependent field, measured by reading its record
literal. That field is a length bounded by 28 by `clippedLegal`. These
counts do not estimate the number of ticket fibers or their checking
time.

## Worked argument

Fix a load `(k,q)`. A live row consists of a selected case `c` and a
ticket pair `(a,r)` for which `caseMass k q lo hi c a r ≠ 0`. For
this row let `A` be the thinned arc set at `failureDate k a r`, as
in `onTape`. The budget `firstBudget q A` depends on `A` alone at
the fixed load. Let the case-specific source ask for length
`menuAt q (v c a r) A`, and let `ell` be that request clipped at the
row budget.

A common menu reproducing the clipped length on all these rows exists
exactly when any two live rows with equal `A` have equal `ell`.
Necessity follows by comparing the two applications of the common
menu and the same budget. For sufficiency, choose one live row for
each inhabited fiber and use its `ell` as the menu request. Use zero
on empty fibers. The requested value survives clipping by
`clippedLegal` and `clippedExact`, and every row in its fiber has
the same clipped length. This is a criterion for reproducing the
given menu requests. The triple branch of `Recipe.firstMass` uses
`orderMass`, so that branch can also admit transports without length
equality.

For a selected case and a description in one of its trace fibers,
both families have zero mass outside the physical event. On that
event, a nonzero mass forces the description's key to equal the
base key by `DrawData.key_of_mass`. The base keys are the same,
since they depend on `onTape.raw`. When the base key fails to match
the selected case, both masses therefore vanish. When it matches,
the ticket pair is a live row. Its two tape recipes have the same
placement and all the same fields by the clipped-length equality,
so the masses agree. The case and trace membership filters use the
same description universe and key functions. Mass equality on
those members therefore gives the same support and `splitDraw`
for any fixed code and offsets. A case check can keep its row and
pricing data and transport its `Quoted` proofs along that equality.

## Remaining inputs

The fiber criterion requires a proof for the actual family of picked
menus, or a new set of per-case quotations for a menu chosen directly.
The fields of `FixedCase` allow a picker to vary by trace and have no
fiber agreement law. Its constructor also requires `FixedChecks`,
which is a separate premise for physical rows and quotations. The
concrete `jointLedgers_rate_pos` supplies the strict rate premise of
`darkOfPos`. Its product bound still needs the staged fiber models
and their summed budget in `darkAndProductOfStaged`. Empty selected
cases need certificates at the literal `integrated`
interface. The existing `roomOfLive` bypasses their zero mass via
the separate per-case book bounds. These are open inputs to the
closed certificate.
