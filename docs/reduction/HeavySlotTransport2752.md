# H2m representative target transport

For rows of the same history use only the target core. Site equality
holds through date 44 by drawSite and direction equality strictly
before 44 by sameDir. These bounds differ by one. In particular
there is no equality requirement on bit 44.

## Physical records

Ledger.Physical on one representative target implies it on every row.

* Realizes for arrival, direct, outer and marker uses the root site
  and direction at t < 44, plus the successor site for outer. The
  first and guard clauses do not depend on the path.
* For a first role, placed uses only the root site. For a guard,
  distant uses the site at 44.
* The first frame is determined by the root site and direction.
  The guard shift is determined by the site at 44. Thus first pins
  and guard shifts transfer from the same representative.

The claims concern physical roles and positions only. They do not
identify the target paths beyond date 44, nor do they transport
helper data. The late hypotheses Grid35 and LastBook still refer
to the actual rows in the schedule.

## From rates to a common account

For a nonempty history take any representative row. Its matchesAt
identifies the physical timeline at the first slot with l. Use the
start field of Selections to change this slot to I.j. Transport the
account along this equality of timelines, keeping the same base,
sink set and per-site deductions. Obtain all physical role facts
from Selections.physical on the representative and the preceding
transport. For arrivals require the precise sorted date in addition
to the installed same-block property. The latter alone cannot fix
the within-block position.
