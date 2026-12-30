# Turning numbered visits into a tape cover

Fix an actual vector f of labels and a label l. Filter the numbered
requests in order to the list J of indices assigned to l. The charge
list proved in HeavyRecordPrefix is J mapped to the full prefix price.
Attach to each index i in J a start (the budget date) and a release
time between this start and the tape horizon. Use a representative
tape in the image W for the coordinates of every start and release.
All tapes in W have the same site at the specified starts and the
same directions on each half-open start-to-release interval. Therefore
all have the same release site, by induction with Path.follows.

For an initially central label prepend the interval from zero up to
its initial release. It has no position price and the site at time
zero is fixed by the owner restriction. For every pair of adjacent
intervals require a positive gap from the earlier release to the later
start. Take the Leg with these two dates and the two sites on the
representative tape. A sufficient price comparison is that Leg.delta
is at most the sum of the exit and previous-request allowances of the
later index. Indeed Leg.bound supplies 1/2048 plus the delta, the
fresh label budget is at least 1/2048, and both allowances are
nonnegative. For the first visit on a label outside S only the fresh
label budget is needed.

Induct on the remaining list, starting from a known release. Prepend
the Leg and the next release time as one Hop. The gap, site and bit
conditions give followsTape and the comparison gives affords. The
union of its intervals is exactly tailDates. Use Owners.run for an
incoming label, Owners.visitAt for an outside label with a first
visit, and Owners.idle for a completely unused outside label. Thus
the resulting Cover uses the exact charge list, and its U is the
union of the indicated half-open intervals even for zero-length
prescriptions. The terminal guard can have a zero-length prescription
at 44. No departure direction is required at the release date.
