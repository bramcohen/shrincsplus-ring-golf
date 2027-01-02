# RL-04. Endpoint tests for a common first-marker menu

Fix a load q and a thinned arc set A. The tape recipe differs between
menus only in its clipped first-marker length. Its triple bit is
decided by the ordered arc set, so it is constant on a fiber of A.

## Triple fibers

On a triple, Recipe.firstMass uses orderMass at the empty set.
It does not read the length. The base, witness, later slot masses,
arrival removals, and guarded terminal ordering all ignore the
length as well. Thus two menus for the same placement give identical
DrawData on a triple. This permits even a constant zero request
on such a fiber. The source's physical validity remains supplied
by tapeFacts.

For nontriples keep the existing equal-clipped-length condition.
For the common menu construction choose a representative from each
inhabited nontriple fiber and take its clipped length. On any other
fiber use zero. The clipping lemma and the fiber equality give the
matching length on nontriples, and the triple identity gives equal
DrawData there. The remaining argument in InteriorCommonMenu2752
transports mass and SourceCheck as before.

## Nontriple fibers

Write m for A.card, g for (missing A).card, and c for
firstBudget q A. The first component of smallLoop is always at
least its initial k. This follows by induction on fuel. A stopping
branch returns k and an advancing branch starts the induction at
k+1.

The first component is antitone in the rate r, even when the
initial numerator and denominator differ. Compare two loops at
the same k and fuel. If the shared guard fails, both return k.
Otherwise the stopping test at rate r is

    B * (c - 8*k).toNat * d
      ≤ (r - m - k) * 3 * (4*g) * max d ((k+1)*1024).

The left side is fixed and the right side is monotone in r.
If the higher rate stops, its result is k and the lower rate's
result is at least k. If the higher rate advances, the lower
rate also advances. Apply the induction hypothesis at k+1 to
the two updated accumulator pairs. The argument does not compare
or inspect the two accumulator values.

The guard in small, its initial k and fuel, and its d do not
depend on r. Hence menuAt q r A is antitone in r. Clipping at the
fixed budget preserves this ordering. For any certified interval
of rates on a nontriple fiber, equality of the clipped requests
at its two endpoints gives equality at every live row in the
fiber by squeezing. If the endpoints themselves occur, this
endpoint test is also necessary for equality of all the requests.

## Use in the physical source

An endpoint check can use any enclosure with equal endpoint values.
It need not enumerate all pairs in a fiber or prove the two rates
on such a pair equal. The exact input for each nontriple fiber is
an enclosure for the rate of each live row and the equality of the
two resulting clipped lengths. The fixed-tag, support and pricing
premises of each selected-case SourceCheck are separate. In
particular this argument supplies neither the endpoint equality on
the actual picked rates nor the concrete first/date row tests.
