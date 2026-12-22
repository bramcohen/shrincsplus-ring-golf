# Deep Start cell allocations

[Start.fromCells](../src/Uniform2754OrderedStartCharge.lean) uses the actual
class costs as the price function. It reduces `StartBound startAllowance piece`
to `Start.covers ticks`. For each active load, date and class this asks for the
common price times the class cost to be at most the allocated ticks divided by
2²⁰. The first class is already covered when the return floor exceeds one.

[The CSV](../data/Uniform2754OrderedStart.csv) has no header. Each record begins
with the width index k (0, 1, 2 for widths 16, 32, 64) and load n. The remaining
234 integers are in date order j = 0 through 25, then class order m = 0 through 8.
They are the minimum of the ordered and terminal allocations for that cell in
the [stopped carrier export](../generators/Uniform2754CarrierStopCells.py).
The class index is the export class minus three.

[The generator](../generators/Uniform2754OrderedStart.py) packs each row in
32-bit fields. The kernel checks that each of the 129 active rows, with
one additional tick per date, equals the corresponding start allowance in
`Uniform2754OrderedDeepTicks`. The total is 513,892,521 ticks. This checks
allocation arithmetic only. The remaining coverage inequalities are open.

From the repository root run

```sh
out=$(mktemp -d)
python3 -I -B generators/Uniform2754OrderedStart.py data/Uniform2754OrderedStart.csv "$out"
head -1 docs/OrderedStartCharge.sha256 | shasum -a 256 -c -
tail -1 docs/OrderedStartCharge.sha256 | (cd "$out" && shasum -a 256 -c -)
```

Build the generated `Uniform2754OrderedStartTicks` after
`Uniform2754OrderedDeepTicks`. Then build `Uniform2754OrderedStartCharge` with
that output and `Uniform2754OrderedStartBound` on the import path.

## Early zero classes

[Start.shortZero](../src/Uniform2754OrderedStartGeometry.lean) uses
`d = Return.floor k j`. An allowed mark has depth at least d, so its
interval covers at most 2^(11−d) sites. The first interval covers strictly
fewer. Every complete cover therefore has more than 2^d marks.

The load n must also exceed 2^d. Count the first ten sites twice. A mark
of depth at most nine still advances by at most 2^(11−d) in this count,
and each owner supplies at most one such mark. A depth-ten mark advances
by at most four. There are at most n+2 marks altogether, so their total
advance is at most n·2^(11−d)+8. It must reach 2,058.

This eliminates all classes when n ≤ 2^d, and classes m below eight when
m+3 ≤ 2^d. Exactly 3,100 allocations satisfy this test, including six
class-eight allocations with n equal to 2^d or 2^d−1. The theorem
`Start.fromRemaining` leaves 27,086 weighted inequalities.

## Filtered routes

[Start.filteredBound](../src/Uniform2754OrderedStartRoutes.lean) applies the
stopping law to the original physical class witness. For classes zero through
seven the ordered draw estimate uses distinct labels. On each route, average
over the first departure from the target direction, including the case with
no departure. [forcedRegions](../src/Uniform2754CompleteForced.lean) keeps the
prefix regions of the original ticket and uses the forced ticket in the suffix.

`Start.combine` allows a direct bound or the resulting filtered bill for each
of the 23,776 remaining cells below class eight. The 3,310 remaining cells in
class eight require a separate estimate because a label may occur twice.
The comparison against the integer allocations is still required in both cases.

## Triples

[Triple.bound](../src/Uniform2754OrderedStartTriple.lean) specializes the
filtered sum to three possible routes. When the return floor is zero the
left and all-depth-one routes each average two forced tickets. The right
route needs only the unmodified ticket. At floor one only the all-depth-one
route remains. At larger floors the class is empty.

## Relative positions

`relative` (namespace `Uniform2754.OrderedStart.Pivot`)
sums one owner's mass over all candidate target sites. Choosing an owner
of largest excess gives an upper bound of one plus a sum over subsets
of size at least two. Each summand is the product of excesses divided
by their maximum, with zero contribution when all excesses vanish.

`shifted` in `Uniform2754OrderedStartShift` uses a permutation of sites
per owner. For a gap D and last marked depth l ≤ D the cap is
2^(-min(D-l,11)), so the excess at D = 10 is 2^l - 1.
`total` in `Uniform2754OrderedStartCount` sums the factor over h-subsets
of q owners. A fixed r-subset occurs choose(q-r,h-r) times if r ≤ h
and zero times otherwise. The distribution hypotheses and the link
to the suffix event remain separate obligations.

## Census bound

`Start.terminal` applies the guard census to the actual load and price.
`Start.terminalEight` specializes it to the eleven-owner class. It
requires both a moment bound and a projected cost within the cell's
allocation. For tight cells additional sibling constraints are needed.

## Last visits and the suffix price

`Pivot.marked` assigns each owner with positive excess to one marked
slot carrying that excess. The owner map is a left inverse on these
slots, even when the same owner has several visits. This bounds the
correction by a sum over marked subsets.

`Pivot.sparseRelative` uses `Partial.pin`, `ceilingPower` and
`sparseCount` on a family with a fixed initial site. It normalizes by
the sparse bound, so the resulting mass can be below one.
`Pivot.bulk` combines this with the marked sum for a nonnegative suffix
price indexed by relative positions. The remaining inputs include
the fixed-site histories, the event decomposition and a uniform bound
on the price sum for each active set of the same size.

## Stopped carrier

`Start.Carrier.bound` uses the ordered transfer for every m < 8 and
j < 26 in the active load range. The score requires the carrier test
and the routed seam. On survival it also requires the physical suffix
with the original ticket recovered from the pair. The recovery proof
leaves the other owners unchanged. `Start.Carrier.triple` eliminates
floors above one and reduces the remaining triple cost to that score.
This module imports W4's `Uniform2754CompleteRouted`.

## Ticket counts for a physical cover

`Pivot.fiberMass` counts target and owner tickets with prescribed offsets
at the census date. `Pivot.returned` shows that a returning owner's last
visit has depth ten. All other owners use their first visit or depth
zero if absent. `Pivot.ticketBulk` applies the correction sum directly
to these ticket counts for a complete eleven-level cover. Its sparse
history and suffix price assumptions are explicit.

## Joint rank and owner restrictions

`Start.frontRows` applies W4's `CarrierEncode.frontPrice` to every
physical class with j < 26. The census date is the first multiple of
four at least ten dates after j+1. Its gap is between ten and thirteen,
and it is at most 36. The cover obligation sees the full physical list
of marks, its class and shape, and the first contacts from j+1.
The row price uses `wholeMean'` with the earlier ranks together with
owner labels in `PrefixCode`. This uses `Uniform2754CompleteFrontCount`.

## High loads

`Start.HighLoad.cell` proves 48 additional inequalities directly against
the allocation. For width 64 and dates 10 through 25, these are class
7 at load 72 and classes 6 and 7 at load 73. The single-marker bound
is 1/2048. The checked cover counts for nine and ten markers give
upper bounds of 3,593 and 12,932 templates respectively. Charging the
remaining conditional probability at one suffices for the two ticks
in each of these cells. `Start.HighLoad.reduce` leaves 27,038 cells
after these and the geometric exclusions.

## Earlier ticket histories

`Pivot.historySum` covers earlier predicates that are invariant under
replacement of future direction bits (`HighSource.Exposed`). Neither
an initial site nor positive conditioning mass is required. The owner
predicate includes every mark for the key. `seenExposure` proves that
these conditions are exposed by the last marked visit. The target
history must already be exposed at j+1. The sum treats one prescribed
vector of offsets per active set.

## Relative positions of rolling seeds

`Start.offset` identifies the relative position of each rolling seed
at the aligned census with the physical owner's position relative to
the target. The first-contact lag is at most ten, so the lane and
target have both reached the same system of coordinates by that date.

## Density of a physical seed pool

`Start.Seeds.bound` supplies `Coins.Density.bounded` directly. For fixed
target site at the initial child, each seed in a row must come from an
owner ticket satisfying an exposed predicate P. With the census key
fixed, the remaining directions can be varied freely. The resulting
tickets inject into a single site fiber. If P is exposed at d and the
census is at s, the density bound is the number of tickets satisfying
P divided by 2^46 and multiplied by 2^(-min(s-d,11)).

## Marked seed families

`Start.Seeds.family` contains all seeds represented by a ticket in the
row. `marked` proves membership for the physical seed under first contact
and the shape conditions. `markedBound` supplies stability under the two
bonus turns, the density bound at the owner's last marked date, and a
cardinality bound for inactive lanes. It allows any earlier owner
predicate exposed by date j+1.

## Rolling prices

`Start.Seeds.rows` uses W4's `rowBins` with tape-indexed owner
predicates. The row supplies its initial target site and earlier rank
and owner codes. The predicates must be exposed by their assigned
dates and invariant under swapping the last two target bits. Membership
on the physical event suffices for coverage.

`Start.Seeds.mixCap` applies an individual site bound for each active
owner and the ticket count for each inactive owner. It takes a common
count ceiling over target tapes and a degree bound on the rolling
table. This estimate can lose the saving from summing over the target
site, so the earlier relative-position results remain separate.

## Averaging prefix counts

`Start.Seeds.joint` factors the owner counts out of the degree mix
for each target tape before averaging. This retains the average of the
product, so a row can restrict the eligible prefixes. The active site
caps are still individual in this estimate.

## Relative key counts

`Start.Seeds.perKey` fixes the remaining direction bits and keeps
the actual distribution of the owner's site. `relativeCount` sums
over the translated target site before bounding owner densities.
It applies to fixed relative offsets and remaining bits of the active
owners. Only the target and the active owners enter this sum. The
density estimate uses the last mark even if a key recurs.

## Summing relative keys

`Seeds.byRelative` groups each active helper by remaining tape and offset
from a given target site. Inactive helpers contribute their full pool sizes.
`Seeds.byJoint` then groups targets by remaining tape and site, and sums
the shared site inside `jointCount`. Both identities hold for arbitrary
rational weights on the remaining target tape and active relative keys.

## Comparison with uniform seeds

`Seeds.fullRelative` counts the histories for a fixed remaining target tape
and active relative keys. Each active helper and the target contribute
exactly `2^s` histories. The inactive choices remain unchanged.
`Seeds.compareRelative` combines this identity with `relativeCount` for
nonnegative weights. The resulting `jointRate` divides the shared-site
bound by the history count and retains the pivot factor.

## Eligible target tapes

`Seeds.liftRelative` applies the comparison to any nonnegative function
that is constant on relative keys. `Seeds.liftTails` keeps the eligible
target suffixes on the right. This lets an archive restrict the original
target tapes to those that admit it and retain that restriction on the
remaining bits after enlarging the active pools.

## Renewal with initial live flags

`Seeds.selected` applies each requested live flag on the occupied lanes.
`Seeds.guardRelative` shows this filter is unchanged by the translation
in `Uniform2754CompleteRelative`. `Seeds.renewJoint` then uses
`Density.testRelative` and averages over the bonus bits. It compares
the sum of renewal counts over eligible target tapes to the expanded
pools over those same target suffixes. The occupied set must contain
the terminal team and every lane with a non-idle action.

## Occupied lanes and admission

`Seeds.occupiedOrders` reads the backward lane assignment. A lane
assigned none ends outside the terminal team and executes only idle
actions. `Seeds.admitTails` translates an admission witness to each
tape with the same remaining bits, restoring a seed for every lane at
the translated site and preserving the terminal live flags.

## Archive cost after joint enlargement

`Seeds.jointAdmission` applies the comparison to one archive on a
nonempty set of target tapes admitting the archive. Its occupied lanes
use the specified live flags. Inactive lanes keep their original seed sets.
After enlargement, the uniform centered account has fee `2^46` and
the usual admission bound applies on every eligible suffix. Multiplying
the archive price by `jointRate` retains the shared-site bound.

## Collecting the archive cover

`Seeds.paidAt` retains a witness for each archive used at a target tape.
`Seeds.collectPrice` exchanges the sums over tapes and archives, then
applies the admission bound on the tapes using that archive.
`Seeds.jointTight` divides out the tape count, giving one charge per
distinct archive for each fixed draw of ranks.

## Rank and team sums

`Seeds.jointMerge` averages the archive cover over ranks using the marked
rate. `Seeds.jointTeams` combines terminal teams. `Seeds.evaluateJoint`
factors out the opening cost for every common lane assignment before
summing routes. `Seeds.initialBound` applies the bin budget to bound the
whole mean for one set of live flags and eligible target tapes. It
requires the target tape restriction to survive the bonus shift.

## Physical rows

A `PhysicalRow` fixes the target site, the exposed target and owner
predicates, a complete mark list, and the permitted prefix codes.
`PhysicalRow.price` bounds the physical piece for a positive number of
helpers by any finite cover of such rows. Each row pays its prefix
count and the sum of the joint opening fees over the initial live flags.
The target tapes come from actual tickets in the target predicate.
Exposure ensures that changing the last two turns preserves eligibility.

## Grouping by occupied set

`Seeds.exactSet` shows that the sum of table entries for one prescribed
set of occupied lanes depends only on its cardinality. It is exactly
`CarrierEncode.degreeRate` at that degree. `PhysicalRow.bySet` uses
this to sum over the live flags and replace each active reserve by
`2^46`. The other lanes contribute their actual seed counts.

## Numerical form

`PhysicalRow.numeric` takes an upper bound F on the rolled degree rates.
For each row, `estimate` multiplies the target ticket count, the product
of the owner ticket counts including marked visits, the prefix code
count, and the sum over degrees of `coefficientAt h * F h`.
The coefficient at h is the h-th power of the base rate times the
binomial count plus the marked correction inside the same parentheses.
The target tape cardinality cancels against its uniform denominator.
This formula still requires a cover and verified degree rates.

## Rank representatives

`PhysicalRow.codedNumeric` accepts a cover by representative tickets.
Only the direction tape and physical path of each representative have
to agree with the original. The prefix code is still read from the
original tickets. This permits fixing the representative rank word when
the prefix code already counts the rank choices.

## Constructing the prefix cover

`Prefix.word` records the owner and directions through the turn at j.
Each row groups physical events by the target and helper words and
the actual selected mark list. Earlier directions fix both the starting
site and the sibling frame. Representatives set each rank word to zero.
`Prefix.codes` keeps the original owner tuple and front rank projections
of events realizing the row. `Prefix.invoiceBound` discharges the cover
hypothesis of `codedNumeric`. The remaining numerical work includes
bounding the sum over realized patterns and certifying the degree rates.

## Choosing a later cut

For a terminal estimate the date s can now vary by cell. A proof of
`validCut j s` requires a multiple of four at most 36 and at least ten
turns after j+1. The same s determines the prefix rank projection,
the marked coefficients and the first rolled table. `defaultCut hj`
recovers the earliest such date. `Prefix.invoiceBound` works at any
one valid date without summing the prices of alternative dates.

## Opening fees at the first aligned boundary

`Opening.Entry` separates a terminal obligation for one label into a
cardinality bound if idle and a terminal input bound if used.
`Opening.ordinary` discharges that obligation for an ordinary account.
`Opening.invoice` combines the labels with the terminal team cost.

`Opening.mixedAdmission` expands only the fresh, active labels outside
the marker set. It retains the marker pools when applying the density
bound. The resulting fee is the product of the per-marker prices and
the ordinary debits for all other labels.

`Opening.Covers` states the archive inequality for a fee on a vector of
lanes. `mixedCovers` derives it given terminal obligations for the markers.
`feeRolling` takes the fee through the archive and team sums to the
rolling table. Each step after the opening uses the existing transfer.
The marker prices and the physical prefix comparison require further proofs.

## First-use charges at the aligned start

`Opening.first` applies `FirstUse.admit` to one label of an admitted
archive. It proves both the unused seed count and the terminal input
bound. `Opening.markerRolling` combines all the markers with the
density comparison on the other labels. The failure date d and start
date s must satisfy d ≤ s ≤ d+3.

`CarrierEncode.markerQuotientBins` applies this comparison to a cover
by rows with quotient owner codes. It bounds the physical occurrence
cost for rows satisfying the stated cover, account, marker and rolling
bin hypotheses. Constructing the rows for a transformed carrier event
and pricing the resulting sum are separate obligations.

## Pricing marker pools

`Opening.pricedVisit` converts a density bound on an ordinary marker
pool to a first-use price. `pricedOff` supplies this density from the
owner width when the helper starts off the target. `pricedDormant`
prices the redirected pool after the near marker spends its outgoing
bit. `markersOfPools` assembles individual prices at the aligned cut.
