# Installed owner trace with two unvisited quarter ordinals

For CERT.3.2.6.C, the installed image gives a witness against supplying
`owner_hcouple_concrete.hdom` by a schedule that copies only the
observed physical answers to their corresponding owner ordinals and
takes GOOD to mean goodness of that observed prefix. The witness is
for the universal `Goodn` conjunct, independently of the work
inequality. A schedule that fills additional coordinates from the
physical table is a different construction.

## Installed trace

The replay uses the successful control of
[SignLogFixedCover2752](SignLogFixedCover2752.md), with the same published
key and message fixture, oracle and installed image. It only adds
observations at the two menu HASH sites. The single paid attempt is at
scan 57,661, column 410. The sign run reaches the successful halt
at PC 0x74bc after 547,853,695 steps and 1,104,091,702 cycles.

For quarter site 11, decode the second packet word using
`SignLogCapChildNamedRing2752.serialNo` at main
`5e1514e33347f592f2874df327d065edc04472d3`. Row 1 is the quarter row.
The word contains `(degree+1)*256 + site*2^14 + row*2^26 + nonce*2^32`.
The first call of a quarter chain uses degree seven and its nonce.
The subsequent seven calls use degrees six through zero with no nonce
in their serial, as in `Uniform2754CallsAddress.quarter` and `unary`.
The three degree-seven calls at this site have nonces 0, 1, 2.
There are exactly three calls at each degree and there is no fourth
or fifth chain. These are measured counts from
[scripts/OwnerStageUnusedSlots2752.py](scripts/OwnerStageUnusedSlots2752.py).
The script checks both image digests before running.

## Why the observed-query schedule cannot give universal Goodn

A quarter is a `.tip 5` in the half shape. Its input list is
`finRange 5` even when the installed run requests only a prefix.
In the bottom-up `embedOwnerTape` at
`b3a4551ff4f645728c7d498c24fd7bba2b659f4f`, `chooseInj` for
this tip is the index inclusion independent of the spare. The tip
itself has unit oracle data. Thus `Fair.fill_at` makes each of its
five output replies exactly the corresponding owner ordinal value.

The faithful schedule for the measured site writes the coordinates
at 0, 1, 2 from the three degree-zero replies. The coordinates at
3 and 4 are never assigned. Set just those two entries of the initial
ordinal array to the same raw answer, for example zero. By
`coupleRun_unused`, both entries retain that answer. Hence
`merkleNodeOf` projects them to equal nodes, and the quarter list
fails `Nodup` at that half join for every spare. Unfolding
`Goodn` up the ancestor path shows failure at the full shape.

The physical table, reached owner result and all observed replies are
fixed in this argument. If a proposed physical Good0 test includes
this successful point, the resulting `hdom` implication is false
for the observed-query-only schedule. More generally it must exclude
every successful point with two unassigned entries in the same
quarter tip, whatever values those points exhibit on their observed
prefixes. The fixture verifies the installed read pattern and success.
It does not establish membership in a specific later Good0 test or
the impossibility of a full completion.

## Statement for the completion route

The physical success indicator and the prefix charge can keep their
existing definitions. To use a Good0 predicate on the physical table,
use the full-completion construction of
[FSOwnerCoupling2752 §5](FSOwnerCoupling2752.md#5-realization-on-table--ω-without-an-extra-factor).
The following form makes the quantifiers needed for the stage
interface explicit.

Fix a post-setup cylinder and the width and legal carry on it. Let U
be its unread source coordinates reserved for the recording and
completion. Let A be the flattened indices of the expanded owner
tape, including the seven intermediate degrees per half or quarter
ordinal, and suppose `#A ≤ #U`. Adjoin `#U - #A` dummy targets.
Record the partial map from U to A on the old-budget prefix. Each
request, target and the decision to stop recording must depend only
on the fixed cylinder data and answers already recorded. In
particular one must stop *before* issuing a request for a repeated
coordinate or target in this recording. After the stop, complete
this partial injection to a bijection in fixed orders on the unused
source and target coordinates.

The resulting table-to-completed-vector map is bijective. To invert
it, replay the recording using the output's answer at the next
requested target. The history, next pair and decision to stop agree
by induction, because the original table's answer was put at that
target. Once the replay stops, the same fixed orders recover the
rest of the matching. Inverse reindexing recovers the whole source
table. Thus A has the exact uniform marginal. The unused entries
are functions of the physical table, so goodness of the **completed**
array is a table predicate. It is no longer required to hold for
every independent initialization of those entries at one physical
point.

One can take Good0 to include the complement of
`Uniform2754.Calls.flawed` on the completed expanded tape and the
test that the old-budget prefix covers the exit being charged.
`expanded_loss` bounds the first component by `Shortage.bill w.owners`.
The width caps give 39, 17 or 27 over 2^36, each bounded by
`stageLoss 0 = 39/2^36 + 1/2^79`. This accounts for the expanded
shortage once. The old-prefix and larger-cap defect conditions
still have to be charged as in
[FSOwnerRedesign2752](FSOwnerRedesign2752.md).

A useful consumer statement permits a different carry on each
post-setup cylinder. In the per-cylinder calculation apply
`owner_ideal_bound` to the local `accept 0 c Screened` with
`c < 54398`, as required by `owner_accept_mean`. The resulting
coefficient `zWidth w * CountScreen.data[0].multiplier / 10^10`
is independent of c. Sum the per-cylinder unnormalized inequalities
with this common coefficient, then supply the good-success weighted
moment directly to `stage_succ_fail_split`. This avoids assuming
that an existential ideal law prior to the price bound has one
acceptance predicate for the whole union of cylinders. If the
post-setup state is fixed on a cylinder, `OwnerEntry.carry` in
`SignLogCapChildOwnerEntry2752` fixes c through the word at 0x18f0
and its type `Fin (newCT 0)` gives c < 54398.

The remaining installed proof needs the class partition at the
actual stopped setup points, the unread-region cardinal injection
for this D, a causal decoder for all assigned reads, and the work
and defect bounds on the enlarged capped prefix. This note
establishes the obstruction to the observed-query schedule and the
completion and averaging argument under those inputs. It adds no
Lean or certificate value change. Census 7.8.5.5.1.
