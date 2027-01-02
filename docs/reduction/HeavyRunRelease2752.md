# Releasing a central run

For one physical helper let C(t) mean equality with the target site at
date t. Use half-open intervals. Define endAt(C,a) as the least member
of {44} union {s < 44 | a ≤ s and not C(s)}. For a ≤ 44 it lies between
a and 44. All dates from a up to this endpoint are central, excluding the
endpoint. If the endpoint is below 44 it is off center. The same conclusion
need not hold at 44.

An initial name reserves [0,endAt(C,0)). A request at d < 44 which
prescribes the entry bit reserves [d,endAt(C,d+1)). This pays even for
a compulsory near bit with no subsequent center, in which case the end
is d+1. Other position requests reserve no bits, even at 45.

Every central date s < 44 belongs to the initial interval or to an entry
interval. Indeed work backward from s until date zero or the first
off-center predecessor d. In the latter case C(d+1) and not C(d) give
an arrival at d. Equivalently use induction on s. If the preceding date
is central, the interval found by induction cannot end at s since that
would force not C(s). The argument works across all block boundaries.

For the forward inclusion, each central date gives a participant at
block s/4, coordinate s%4. Pull that label back along the block listing.
The actual meeting interval and agreement of its read prefix with the
draw put this coordinate in localBits. Entry dates additionally require
the ordinary prior bit or a fixed near direction on the name fibre.
For the reverse inclusion classify each required local bit as central
or an ordinary entry. Use the preceding induction for the former and
the assigned request itself for the latter. The near bonus uses its
own request. These two inclusions separate the proof of the reservations
from the distinctness and price inequalities between consecutive visits.
