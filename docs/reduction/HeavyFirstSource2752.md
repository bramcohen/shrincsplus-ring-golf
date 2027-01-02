# H2m first-row source without an import from a pending branch

Use the interfaces of worker 2 at 7ffe19d081, in particular the
definitions requiredCells, extendList and takeCount of
Uniform2752LargeFirstPlan and the gate and selected price of
Uniform2752LargeFirstBands and Uniform2752LargeFirstTotals. The public
parameter r is the first price numerator for the date, load, endpoint
and triple flag. The following proof uses deep_route already on main.

## Family and plan

Enumerate the image of the powerset of arcs under ordered and filter
by Enumerated and the required triple flag. HeavyHeadPrivate proves
this gives all enumerated lists of the chosen flag. In particular it
contains the list returned by deep_route.

Use worker 2's demand. For at most five arcs and at most 144 gap
cells use windowDemand. Otherwise use the number of gap cells minus
the floor of C(2)/4. The latter is at most the height-two term of
windowDemand, because each gap cell generates four distinct residues
at that height and different cells have disjoint images. Subtract
four times eta from either result with natural subtraction.

If demand exceeds eight times remaining capacity choose capacity
plus one. Otherwise start at length zero with fuel equal to capacity,
and use the same strict price test as extendList. Legality is preserved
at each increment by the test eight times current length < demand.
This proves the disjunction in deep_route for either branch.

## Charge

Use the gate regular and blocked at j and prior before j. For each
flag sum routePrice over its family. Each summand is nonnegative by
the marker expansion. On a deep draw one of the two flag sums is
at least one using the supplied list and plan. At the other flag
only nonnegativity is needed. A deep draw also satisfies the gate.

For any endpoint, compare indicators pointwise after imposing atPeak.
Average and move the two-element sum outside both averages. The
support test holds automatically at dates 26 through 35 for all k.
Apply date_partition to recover the dates inequality. The selected
price and the gate fields now hold by construction. The remaining
proof inputs are the physical books on selected timelines and the
numerical Bounds for the installed tariff.
