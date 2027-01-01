# L.4.5 late chart and shape audit

**Verdict SOUND by source inspection at `0f2ed543ee`.**
The roots are `Uniform2752NativeChart41Fast.audit41` and
`Uniform2752LateProfilesFastDP.shapeBound`.

For the chart, let d be the date index and a,r the invoice
indices. The check `Audited 40 chart41` uses dates 3 through 17.
When `a + r > 4`, the chart is zero and `Census.cut4`
gives zero for the packed invoice target at parameter 40.
Within the triangle, the linear index is
`25*(d-3) + 5*a + r`. Since `a,r ≤ 4` and
`5*a+r < 25`, division and remainder by 25 give date
offset and cell index. Division and remainder of the latter
by 5 yield a and r. The chart then takes both date moments at
d and the due values at `(a,r)` and `(a+1,r)`, with the
second index in the six-row due array even at a = 4.
The target is exactly the ceiling of their weighted sum
scaled by `2^72`, by `lateEq` and `latePrice`.
The rectangular array has 375 entries, with 225 in its
guarded triangular domain. This counts the domain rather than
assuming a particular invoice entry is positive.

For the shape bound, a row invariant fixes every cell with
right endpoint from the current lower bound through `size h`
to `packed h l r 31`. Each legal transition goes to an
endpoint strictly beyond r and at most `size h`. It can
therefore use the established upper-row invariant on the
same packed recurrence. The block induction first extends
the invariant over the upper half, then uses that extension
to construct the lower half. At the terminal endpoint
`size h` there is no legal outgoing transition and the
packed value is one. The resulting sweep at `l = -1, r = 0`
is exactly the packed value used by the general counting
bound. For `2 ≤ h ≤ 11` the array access is within range,
and for `m ≤ 30` its digit is precisely the one bounding
the template count. The theorem is an upper bound on template
cardinality.

Both roots print axioms in the source. No VM or axiom report
was obtained in this audit. Keep the recorded L.4.1
prerequisite for integration.
