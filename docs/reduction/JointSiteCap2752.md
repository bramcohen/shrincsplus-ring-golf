# Selected arrival cap and full cell bound

Measured by running [JointSiteCap2752.py](scripts/JointSiteCap2752.py)
on the selected BandPlan using the same load, caps and rates calls as
Uniform2752InteriorBandTicks.replay. Across 9704 bands (count obtained
by summing lengths of frozen.caps) the 1707904 arrival prices have
maximum **3681**, attained at u=16, q=27, j=4, triple=false, e=27,
arrival flag 7, date 15. The script checks every positivity bit too.
The maximum is for arrivals, excluding terminal prices and slot maxima.

Exact arithmetic for the full cell at f5232030e8 follows. In blockSites
the four dates are 4b+l, the row is f/2, corresponding to arrival flag
2*(f/2)+1. For b < 11 and f in labels b these are within the measured
table. The previous cap changes exit filters only. The bound below
does not depend on the radix, provided the same book is used throughout
each rank calculation.

Use L = 2^320 and D = 4096 * 360360 * 32^14 as in the packing audit
(PR 589). Let p be the maximum site. For a table with i free arrivals
the unrounded sum is at most L/(1024^i i!) by conservation. For forced
m use i=m and weight ≤ D(p/32)^m. For plain positive m use i=m-1
and at most four weights each ≤ D(p/32)^m/(4096m). Plain zero costs
at most DL before rounding. Thus every m contributes at most

    DL (p/32768)^m / m!

before rounding, including both tags together, since a term goes to
only one tag. The ratio p/32768 is below 1/8. Sum over m=0..4 to
get at most 8DL/7. The sixteen ceilings on each of at most twenty
terms add at most 320 D 128^4 < DL/128 since p/32 ≤ 128. Therefore

    t.2.2 ≤ (8/7 + 1/128) DL < 2^421 < 2^431

by integer multiplication with the stated D. This restores the smaller
bound for the selected grid while retaining the counterexample for the
looser generic site assumption. Arbitrary flags outside the table
are unnecessary.

This is an exhaustive Python measurement and a paper implication.
For Lean, certify the site inequality on the selected cases using
BandRates.Cert.arrival or direct evaluation of finish. The replay
uses Fold's price and transport routines. It does not prove their
equivalence to the Lean implementations or a kernel-checked cap.
