# Wide Trio bounds for the three narrow clients

Checked TrioReuse2752 at 7987cb53d1f44c4632fd1651b60aa172b52e4ded
against main cee444f0a. The left sides of earlyGoalWide and earlyGoal
use the same earlyMax, Helpers and second moment. At indices 6, 7 and
8 the wide caps 57927, 67118 and 77463 are respectively below 59584,
69013 and 79596. Apply transitivity separately at each index to get
the exact three finalInputs arguments. No comparison at other indices
is required. The two charge terms in digitsWide use the same value
expression as TrioJointFinish. Give it the fresh local name chargeWide.

The three existing wide prices contribute 107254745, 117111639 and
117455250 units of 10^−12. Their sum is 341821634, below 352614000.
Addition and transitivity therefore retain the existing TwinJoint
ceiling. ExtensionSplit needs only a change of import. Keep both
narrow finish modules intact for any remaining clients. Report the
gross planned 5945 B less the net size change across the three clients
and LatestWide, subject to graph validation. No charge change.
