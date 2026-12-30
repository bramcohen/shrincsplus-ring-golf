# Installing the release prices

The near cost can be enlarged before constructing the prefix function.
At each destination allocate its entire nearCap/2048 to the name of
the optional marker if its slot is strictly earlier. Otherwise allocate
zero. This is fixed on the partial vector and the sum is at most the
cap by nonnegativity and singleton support. It even works on a row
where the marker has joined, since we may leave its allocation unused.
For the immediate case named_cost bounds the needed delta and the
predecessor condition guarantees that the allocation is present. For a
joining marker use the central maximum instead. No second marker or
extra charge outside the existing budget occurs.

To avoid a dependence of the prefix proof on the prices being installed,
instantiate the schedule first with zero exit prices. The exit cap is
nonnegative as the sum of a natural and nearCap divided by 2048. This
initial installation fixes only the ordered positions, their dates and
the width used in the source proofs. Compute the central maximum and
the singleton allocation on these positions. By HeavyExitPrefix the
former is local, and its nonzero witness is an actual exit. Apply
Register.Exits to the two prices and install again. The projections
for positions, dates and width are definitionally the same because
Setup.install assigns them directly from the order and rate inputs.
In the final installation Setup.paid bounds both prices together at
the actual name, hence each individually.
