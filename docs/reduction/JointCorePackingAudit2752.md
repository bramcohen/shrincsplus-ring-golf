# L.3.2 packing and defaults at f5232030e8

M13 review. Exact figures by arithmetic on BandCore and JointLedgerBuild
constants. Let L = 2^320, D = coreK.den = 4096 * 360360 * 32^14.
Assume all four sites at most 65536. This is a separate rate obligation.

## Cell bound

The proposed inference to 2^421 from that cap alone is NOT SOUND.
Take the plain core with sites [65536,65536,0,0], hi ≥ 1, c=h=0,
using actual rank tables, positive entering and exit limits. The m=0
term contributes DL. In m=1 the two weights each equal D/2 by weights.
In rankAtom the fraction with live r u 4 false is 7/8 for r=1 and
3/4 for r=2 (respectively three and two remaining bits). Thus the two
table sums at arrival index zero are at least those fractions of L
by ceiling and conservation. The partial sum is at least 29 DL/16,
already greater than 2^421. This tests the cap implication, not reachability
of these sites from a priced case.

The actual 431-bit guard is SOUND under the cap. For table arrival index
i, total rank mass across masks at fixed exit is bounded by

    n (16n)^(c+i+forced) 4^i.

Indeed each free arrival has at most four day choices, each token has
16n unit atoms, and filtering an exit only removes mass. Divide by the
masks denominator and sum the sixteen ceilings. This bounds vw.2 by
L/(1024^i i!) + 16.

For forced rows at m=0..4 use i=m and weight ≤ D 2048^m, by bounding
each falling factor by 65536. For plain m=0 use D and i=0. For plain
m=1..4 use i=m-1 and at most four weights each ≤ D 2048^m/(4096 m)
by the scale formula. In BOTH branches the non-rounding part for each
m is at most DL 2^m/m!. The sum through four is 7 DL. All ceiling
errors together are at most 5 * 4 * 16 * D * 2048^4 < DL.
Thus t.2.2 < 8 DL < 2^424. Nonnegative mask fields in either tag
are bounded by this same combined sum, so there is no carry.

## Default audit

* rankTable at the representative book gives some for each queried mask
  with force ≤ 4 and positive dimensions. Its ideal table must use the
  corrected book for physical identification. The bound above keeps
  every core fold in some, so neither outer getD [] discards data.
* A forced row reads its own tab. Plain zero reads tab zero. Every
  positive plain weight comes from a site > 32c, so its tab was built.
  The site index is below four. For nonempty support the table count
  is five, otherwise active is one. The weights list covers active.
  The cell test ensures h ≤ c+m+forced and the outer loop ensures
  h ≤ after. For plain positive m, table forced = 1 and i = m-1,
  giving the same exit limit. Thus no needed inner lookup defaults.
* Rates.finish produces four arrival vectors of length 44. Demand
  f < 8 and b < 11 before reducing blockSites. For slots check the
  44 by 8 shape separately. Exclude absent forced modes or prove
  their physical weight zero. These conditions cannot be dropped
  merely because lookup has a default.
* UNCLEAR for complete L.3.2. Rates.site includes I.e, direct and
  transport terms. Bounds on u,q alone do not constrain arbitrary
  Inputs (take e = 65537 at live s = 11, j = 11). Supply the actual
  case and transport bounds or certify the site cap on the finite
  family. Neither the packing lemma nor getD guarantees success of
  roundedValue or proves the physical row inequality.
