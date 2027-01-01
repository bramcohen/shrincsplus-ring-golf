# Coverage with repeated keys (6.2.2.13)

The existing crossSum is sufficient only if a single charge function
on emitted row *values* works for all occurrences. That restriction
is unnecessary. For example, two equal tail rows of allowance
(0,0,1) may arise from distinct physical charges (1,0) and (0,1).
Their sum fits (0,0,2). No one pair fitting (0,0,1) dominates both
charges individually.

Use any occurrence types α and β, lists xs and ys, projections
C : α → CoreRow and T : β → TailRow such that xs.map C = A.core
and ys.map T = A.tail. Charge pairs P : α → Pair and Q : β → Pair.
Require Fits separately on each occurrence against the local fee
of its projection. Require every demanded pair below the common
sum of P on xs and Q on ys, with the usual zero condition outside
the valid keys. Then Cross holds for rawFee. Rewrite the two
flatMaps by the list equalities and flatMap_map. Apply sumFits on
the original lists. Add the two inequalities by addFits. For any
two demands use the left bound from the first and right from the
second and apply fitsBelow. The invalid case uses the zero pair.

For a concrete tail list take occurrences (c,m,h,row) retaining
each successful emitted result. Mapping to the last component
commutes with filterMap by induction and with flatMap by map_flatMap.
Hence emitCell and emitTail supply the exact ordered list required.
No matching or injectivity of folded keys is necessary.
