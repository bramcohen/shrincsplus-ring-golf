# HT3 first entry cost projection repair

The exact simulator proves a result at a symbolic cost `cost` together with
`cost = ⟨i, j, 1, 1⟩`. The final consequence asks for inequalities on the
projections of `cost`. Rewriting the equality in that goal gives
`i ≤ 61149`, `j ≤ 61296`, and the two unit counts. The first two are
already `hi` and `hj`; the latter are definitional equalities. The
machine endpoint and stored value are exactly the two fields supplied by
the exact simulator. This repairs the application type mismatch without
changing the theorem statement or adding a premise.
