# Expanding the selected first routes on conditional tapes

Use the actual FirstCover.choices and Small.routePrice on main. Parameterize
the public branch by its finite set of large lists, requested length and
demand. This specializes to FirstCover.selected in 7ffe19d081 with the
filtered routes and the two plan fields. No FirstRow definitions enter
the expansion.

Form the finite set lists(n,S) by adjoining a head x from S and a
tail from lists(n−1,S minus x), with just the empty list at zero.
The map from head and tail to their concatenation is injective. By
induction this enumerates exactly the distinct lists of length n in S.
Define the coefficient recursively by one on the empty list and
weight(head)/c times the tail coefficient at c−8, using natural
subtraction and rational division including a zero denominator.
Induction and finite distributivity now give choices as the sum of
coefficient times continuation over lists(n,S).

For S the occupied small markers, extend this sum to lists(n,univ).
Indeed any passing joint injection on the large and small markers
witnesses occupancy of each small marker by taking its index in
the right summand. Hence every added term vanishes. Restrict instead
to lists of interior markers, as a positive weight for a small marker
requires a nonempty part. An oversized joint list has no injection
by pick_size, so the explicit size check can be deleted as well.

The resulting index is a dependent triple of public large list,
ordered interior small list and joint injection. A term pays its
nonnegative coefficient exactly when all its physical marker tests
pass. In the owner-conditioned envelope, retain the gate, timeline,
guard list and fibre equations for these tests. Take a maximizer
when the envelope is positive, expand its trial exactly over this
one public index set, and then allow a different witness for each
index. The resulting sum of coefficients times existence indicators
is an upper bound. This step is only before averaging the ranks and
other residual draws. It does not charge the first-root tariff
separately per witness or per route.
