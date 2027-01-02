# Installed reader hit bounds and the population assembly

This note checks the interfaces at bundle-0101e `c68442e888`,
astra-w21-measure `c4d804516f`, and astra-w23-issued-roots
`4bd0292a0b`. It covers checklist items R.13.6.1, R.13.6.2,
and R.13.8.1.

## R.13.6.1. The four hit bounds on the installed grid

Fix the signed rows, installation sites, and one back map. Let
`B = installedDraw rows Q sites back`,
`GD = WalkGates.installedGridData rows Q sites back`, and
`Tf = WalkGates.installedTf rows Q sites back`. Use the same
`MemberTab` for all three. Write `n = Q − 6`. The two
equalities `GD.Δ = B.layer` and `GD.gate Tf = B.gate` are
`WalkGates.installedGridData_Δ` and
`WalkGates.installedGridData_gate` for these arguments.

- On a usable exterior, `installedD0` and `installedA` reduce
  to the indicators of the exact existential `HitDQ` and
  `HitUp` events. The two required inequalities are equalities
  after simplifying the usable branch.
- For the middle term, the two alignment equalities identify the
  service, `M`, and `hid` in `HitMid` with their counterparts
  in `drawMids`. Unpacking `Ask` gives `hitMid_iff_mid`.
  If a bounded `HitMid` occurs, the term at its index contributes
  one to `middleCount`. All other terms are nonnegative.
- The rational cast of `J` is the indicator sum of the `First`
  states. At each index in range, `r6Kind` selects `.seed`
  exactly when `First` holds, because that check comes first.
  Thus this sum equals `liveJ` on the same states.

These steps are already implemented by `LiveFees.installed_hD0`,
`installed_hM`, `installed_hA`, and `installed_hJ`. The named
leaf can package the four results on canonical `GD`, without
requiring an independently constructed `GridData` or a fibre
transfer statement.

## R.13.6.2. The transfer uses a count of opportunities

On the existing `r6Kind`, the three hit coefficients on the right
are triggered by hits themselves. In particular, the current
middle term cannot pay for any positive mass of middle hits.

Write `D, M, A, H0, Z, Hu` for the installed charges, and compare
them per exterior and column. All terms vanish off usability.
On a usable exterior, use the two alignment equalities from
R.13.6.1. For each of the following three comparisons the
indicator summands are nonnegative.

1. A step classified `.middle` has `HitMid`, hence `Mid` on the
   installed service. The indicator for that classification is
   at most the corresponding indicator in `drawMids`. Sum over
   the bounded step indices to obtain `Z ≤ M`.
2. A step classified `.deep` has `DeepEvent`, the left disjunct
   of `HitDQ`. A step classified `.low` has `HitDQ` directly.
   The `.guard` kind is never selected. The two contributing
   classes are disjoint at each index, and their coefficients
   `Menu.m` and `floorQ` are each at most `floorQ`. They can
   occur only in a row with `D = 1`. Thus
   `H0 ≤ n * floorQ * D`.
3. The `.upperI` kind is never selected. The `.upperS` kind
   implies `HitUp`, so its indicator is at most the row's
   existential indicator `A`. Thus `Hu ≤ n * rateP0 * A`.

For the constants, `floorQ = 2^−128`,
`readerM = Menu.m = floor((2^64 + 130)/131) / 2^185 ≤ floorQ`,
and `readerGamma = readerM / (1 − 24 * readerM) < 1` since
`25 * readerM < 1`. The bound `Q − 2 ≤ 2^127` gives
`n * floorQ ≤ 1/2` and `n * rateP0 < 1`, using
`rateP0 = 1/(131 * 2^121 − 33)` and
`131 * 2^121 − 33 > 2^127`.

Sum the pointwise comparisons over the installed exterior and
both columns. If `eD` holds, then
`sum D ≤ sum H0 ≤ (n * floorQ) * sum D`. Nonnegativity and
the strict scalar bound force `sum D = 0`. The same argument
with `Hu` forces `sum A = 0` from `eA`. For `eM`,
`sum M ≤ readerGamma * sum Z ≤ readerGamma * sum M` forces
`sum M = sum Z = 0`. This argument concerns the current formulas.
It does not supply a positive-hit witness on the concrete
installed population.

There are two distinct pieces of the existing conditional proof:

- The pointwise fee budget is valid for this classifier.
  `installed_budget` charges each classified step through
  `budget_of_kinds`, uses `r6_star_le` for the suffix count,
  and treats unusable rows separately.
- Given `famD`, `famM`, and `famA`, the three
  `e*_of_fibre_hits` theorems prove the aggregate transfers.
  For each fixed class, reindex the underlying full sum by
  the supplied base–fibre equivalence. Constancy of the test
  on that fibre and the hit count bound give rate times the
  number of eligible points. Cover the DQ and upper events by
  the union of their class hits. For middle, sum the bounded
  step indicators and commute the step and row sums. The
  supplied fee identities recover the right sides.

To obtain a nonvacuous bound, the right-hand charges need
pre-hit opportunities. The 9.5 middle-pair argument in
`TagReview2752.md` identifies the needed separation: the hit
pullback uses a winning probe, while the payment pullback uses
the active request. Construct both on the same installed draw
and prove that the opportunity test is stable along the
counted fibre. Supply the actual paid fee for this opportunity
schedule, including its relationship to the tagged suffix
fee. Charging an opportunity by definition proves neither
that relationship nor the fibre upper bound. The supplied
conditional budget cannot certify a replacement classifier
without its corresponding fee proof.

### Existing opportunity-fee interface

The bundle already separates hits from fees in
`Uniform2752ReaderAccounts.Account.ofWalk`. For a snapshot
and a bid at each step, `D0`, `M`, and `A` count
`hit ∧ low`, `hit ∧ mid`, and `hit ∧ high`.
`H0` and `Hu` sum the bid fees, and `Z` counts
`Bid.middleLive`. Only the first three terms inspect `hit`.
`Account.input` covers an existential hit when every hit has
a billed bid. `ReaderStepFees.low_sum`, `middle_sum`, and
`high_sum` then sum the supplied per-step population bounds
on this same account.

There is also a path budget for those bids. Use
`Account.paid`, then `ReaderFee.path_budget` with `silentBid 6`
on seed and padding indices. The last step has to identify
the sum of bid fees with the fee of the *same* physical tag
and suffix. `Uniform2752ReaderActual.PhysicalTag.fee_eq`
identifies the rate sum using the actual replay views and a
`PrefixBudget` proof. Its suffix has length `q − 4`.
For the reader obligation take `q = Q − 2` and prove that
these views are the installed suffix states used in the hit
predicates. The length equality alone does not identify the
snapshots, proposal, or table.

For the middle population inequality,
`ReaderProbeClasses2752.flow_eM` on astra-w23-issued-roots
already accepts separate cover and charge inequalities.
Its cover side uses weighted winning probes, its charge side
uses weighted nonempty requests, and `flow_average` supplies
the aggregate rate comparison. On a replacement opportunity
schedule this can supply `eM` directly, once the same-draw
cover and charge comparisons are proved. The weaker
`CanMove` premise transports mass between request rows
after replacing one label. It does not identify individual
rows or keep their opportunity tests constant. The current
`ConcreteDirectSpec.famM` instead requires a per-step product
equivalence with a fibre-constant test. An aggregate proof
can enter through `RemainingReaderHypotheses.eM`, or through
a constructor taking `eM` directly. It cannot by itself
construct `MiddleFibreFamily` or pay against the current
hit-dependent `installedZ`.
`ReaderProbeSeed2752.CanMove.ofSeed` on the same historical
branch reduces the flow to a shared finite seed, two request
maps, their left and right marginals, and preservation of the
old requested label on the positive-weight source rows.
`Uniform2752ReaderMiddleSide.selected` already gives the
selected label and operand on a hit. Its unary branch also
selects visible sources, so a pre-hit request needs the
unary `hid` test before it enters the winning-mass calculation.
For half calls the existing `Elig` tests already include `hid`.
The ordered cache has a concrete supplier for the exclusion
cap. `Ordered.lookup` returns either an empty list or the
labels of present ranks at one sector. `columnIndex` injects
that list into the sector's `Rank`, whose width is at most 25.
When `Cache.valid` holds, the chosen value belongs to this
list. The exclusion set is therefore its finite image with
that chosen value erased, of size at most 24. The ordinary
record's middle data preserve this exclusion set through
`Examined.raw`, `middleData`, and `middle`. This supplies the
cardinality premise for the ordered cache, with the
conditional label law still to be established.
The ordered column also gives an exact local invariance
check. Fix the present ranks and the chosen rank. Replace
its value by a label outside the old exclusion set. Since
the old column is nodup in an active variable slot, its
exclusion set consists exactly of the other ranks' labels.
The replacement changes only the chosen rank and leaves
that same set after erasing the new chosen label. This
identifies the local exclusion sets on the two sides of a
label edit. It leaves the cache, row reweighting, and
request-preserving seed maps to the population proof.
The hidden-prefix replay can reuse two historical proofs
from `fea73fa26`. The list proof compares middle answers
using paired candidate sources and equal words for the
unskipped candidates. The public replay induction compares
two runs with equal initial public state, equal releases
and next states along the visited hidden prefix, and equal
labels away from the changed coordinate. The installed
paired-list and release premises must come from the same
signed rows that supply the statistical coupling.
For the low and upper terms use the analogous
`StepBound` premises at `Bid.lowFee` and `Bid.highFee`;
the bundle does not obtain them simply by changing the
classifier.

### Locating the outcome in each family test

The family definitions give a precise starting point for the
missing opportunity map. In each row below, keep the same fresh
ask at the same installed suffix index. Separate the opportunity
conditions from the last equality in the hit test.

| Family | Conditions on the opportunity | Equality counted inside the fibre |
| --- | --- | --- |
| Deep | `deepAt` returns the cell and `miss` returns a location and candidate label | That label equals `Δ.U` at the returned location |
| Quarter | `Q.decode` returns the ring and the availability test selects its first unavailable side | The selected operand equals `Q.Z` at that side |
| Middle, unary | `M.decode` returns the ring, `selU` selects a source, and the source is hidden | The operand equals `M.val` at the selected source |
| Middle, half | The decoded ring and the ordered eligibility tests choose the left or right source | The chosen operand equals `M.val` there |
| Upper | The query is an upper cell and a chain query, with its live word unavailable | `U.liveOp q = U.liveLab q` |

The implications from a hit to the corresponding conditions
follow from `DeepEvent`, `QData.Hit`, `MData.Hit`, and
`UData.Hit`. This table does not assert that the conditions are
constant on the necessary fibres. That proof must preserve the
prefix history, request, selected location or source, and the
relevant availability and eligibility tests while the counted
coordinate varies. The opportunity classes must also match
the actual bid rows, including the precedence at seed and
padding indices. The three hit implications alone provide
neither priority disjointness nor the physical fee identity.

In the bundle the physical tag takes its classifier from
`TagLeafProjection.desk` through `ReaderLeaf.physical`.
`Uniform2752ReaderPanels.panels_cls` exposes the proposal as
`seedBid desk.quote`. `PhysicalTag.covers` then supplies the
suffix fee and mark transfer from the actual walk views, with
explicit prefix links, cost, and event premises. Thus the
concrete opportunity and fee comparison belongs at the
chosen desk and shared suffix, before constructing
`ConcreteDirectSpec`. The fact that
`defaultTagLeafProjection` can use an inactive bid is another
reason an arbitrary projection cannot supply this comparison.

### Uniform row-7 fee supplier

`ReaderRow7Suffix2752.row7_covers` offers a second way to
prove the fee comparison. A uniform row-7 desk pays `floorQ`
at every unframed ask that is padding or uncached. It does
so independently of the target predicate and charges at most
one tick per step. The classifier's analytic charge can use
the existing `LiveKind` rates, all bounded by `floorQ`, if at
most one kind is assigned per step. Show that each classified
opportunity lands at the same suffix index in `row7FeeSet`.
Cardinality monotonicity and `row7_covers` then give the
physical fee bound. This route permits the analytic kind and
actual desk row to differ.

`r6Kind_eligible_ask` and `installed_upperPlain` at W22's
`06325a2a9` supply the ask, freshness, and unframed checks
for the current charged steps. The opportunity classifier
needs the corresponding implications before the final hit
equality, and coverage under its priority order. For example,
deep uses `miss = some (μ, operand)`, hence a unary or pair
location because `miss` returns `none` on seed and out
locations. Quarter and middle use the packet shape from
`ring_shape`. Exclusion of seed and padding, and disjointness
or an explicit charging rule at any overlapping branch, still
have to be proved for the full schedule.

The historical `ReaderLiveCounts2752.md` at `4bd0292a0b` §5
identifies the two special deep rates by the input location
returned by `miss`. A row-45 degree-35 input is `.low`, and
a row-45 degree-34 input is `.guard`. Other deep inputs and
quarter inputs use `.deep`. For upper chain packets, step
zero uses `.upperS` and later steps use `.upperI`. These
tests select a price before the operand comparison. They
allow the existing `budget_of_kinds` theorem to bound the
analytic row total. The row-7 comparison still needs the
same-index check on the physical suffix, and the population
inequalities still need the tests' conditional laws.
`Uniform2752ReaderDeepLaw.miss_position` relates the input
rate test to the old price indexed by the output cell.
In a unary call the input degree is one higher. A pair
call starts below row 45 and uses a degree-zero child.
The relation makes the existing `deep_law` price exactly
the selected kind's charge on any supplied uniform class.
At a step without an opportunity, the analytic row is zero
and its fee is zero. For a selected kind, every analytic row
fee is at most `floorQ`. Thus nonnegativity of the actual
fees and payment of at least `floorQ` at every eligible ask
are sufficient to compare the analytic row total to the
actual fee sum term by term.

W22's `ReaderMatchedChargeCount2752` and
`ReaderInstalledFeeReplay2752` at `3646d9633` supply the
same-index comparison on the old charged schedule, under
`Copy.Matches` and the tree, tape, digest, and lookup
equalities. The cardinality proof maps each classified index
to the same physical index and applies
`row7FeeSnap_of_matched_ask`. For the opportunity schedule,
the same proof uses `opportunity_eligible_ask` in place of
`chargeAsk_of_r6`, and counts the indices with
`opportunityKind.isSome`. The matched-copy hypotheses and
physical tag are shared. The replacement still needs the
matched-copy hypotheses on the final population.
The old seed and padding charges carry over to this
classifier. A `First` snapshot is an unframed, uncached
form request, and `starQuery` is disjoint from `Form`.
Every padding snapshot selects `.suffix`, including repeats.
Extend the schedule by `none` on unusable rows. All
opportunity counts and `drawStars` then vanish there. On a
usable row, use the analytic budget and bound `drawStars`
by the padding count. This gives the pointwise budget on
the full grid from the comparison on usable rows and
nonnegativity of the fee on every row.

For the six kinds used by the current classifier, the source
provides a route to that exclusion. At one step all witnesses
must use the same query, by equality of their `Run` states.
`Physical.separate` excludes simultaneous quarter and middle
decoding in the installed ordinary record. `ring_shape` and
the upper shape exclude both deep and form queries. The
installed upper low byte is zero or four, distinct from the
ring and deep byte 231 and the padding byte 255. In the deep
case a `Salt` or `Coef` form conflicts with byte 231. A
`Bottom` form identifies row 45 and degree 35 by
`Bottom.packet_indices_eq`, so `kind` is seed or out and
`miss` cannot have returned a location. Thus the checks can
be made before comparing any operand with its hidden value.
In particular a `HitMid` supplies the middle decoding and
a hidden request. The packet shape gives an unframed,
nonpadding call outside `Form` and the deep domain. The
installed quarter and middle decoders are disjoint by
`Physical.separate`. Thus the classifier selects `.middle`
on that hit. Summing over steps on the aligned installed
grid bounds `drawMids` by the opportunity count. The
factor `readerGamma` still comes from a population law.
A deep hit likewise supplies a missing location, hence
the classifier's deep, guard, or low opportunity. A quarter
hit supplies its first missing zero and the quarter packet
shape, which takes the `.deep` rate. The two hits therefore
give request coverage for the `HitDQ` branch before the
projected-word law is applied.
For an upper hit, the installed cell has low byte zero or
four. It bypasses the ring decoders and is plain and
nonpadding. `UpShape` excludes the deep and form branches,
so the unavailable chain request selects the upper rate.

The mark still uses the visible key
`(tag, snapVisibleKey view)`. `Desk.bid` receives the stripped,
decoded history and the query, so a target supplied separately
per installed row cannot serve as that bid. A sufficient proof
supplies one target set per visible key whose membership
covers every marked continuation using the key and whose
cardinality fits `physicalCap 7`. Equivalently the union of
the necessary answer sets at that key must fit the same cap.
This mark obligation and the stable-fibre hit counts remain
separate from the row-7 fee estimate.

## R.13.8.1. Which population must be shared

`ReaderPopulation2752.gridBounds_of_place_pop` is an implication.
Its `count`, `source`, `path` and residual quantities refer to
one exterior `Ω` and the same two half-word columns. The current
bundle already implements a conditional specialization of that
argument through the following route:

1. Fix one `ConcretePopulationSpec S`. Choose the rows, member
   table, sites, readout, and back map from that same `S`.
2. Use `winnerIssuedInput` on the chosen winner spec or supply
   `ConcreteDirectSpec.h_issued` directly for those same
   `S.rows` and `S.back`. In `boundsOpenOfInputs`,
   `grid_agreeStep_of_issued` transports this evidence to the
   canonical placed gate. The direct scan also uses `S.back`.
3. `remainingReaderHypotheses_of_spec` uses the installed
   hit suppliers and budget from R.13.6.1, the three supplied
   fibre families from R.13.6.2, and `countedPopulation` and
   `drawCharge_at` for the launch and marker bounds. In
   particular its cache, projection, marker set, and
   `runTrial` are all formed with `S.back`. Its suffix
   residual uses `hL_pop_of_localPool` on the same pool.
4. `BoundsOpenHypotheses.bounds` uses `S.count` for discarded
   mass, and `source_counts` for the suffix fee and event on
   the tagged rows. Its path uses the installed place-grid
   population theorem. No application of the pointwise
   residual bounds to a fixed exterior is needed.

The measure branch's `ReaderMeasureSpace2752.Space` gives a
dependent weighted draw. A fine index contains the early draw,
column, and auxiliary index. It then samples the free table
and suffix, and proves total mass one. The issued branch's
`measuredPopulation` takes a finite index equivalence on the
*already installed* exterior and columns and explicit
equalities for the destination, secret, and coins. Its output
is the launch/marker pair on that draw. It does not identify the
measure branch's draw with `S`.

The missing instance must therefore align the joint laws or
give a ticket bijection with the required pushforwards.
It has to identify the actual selected member tags, placed
tables, columns, usable flag, saved coins, and suffix walk
before transporting the fee and residual counts. Agreement
on the quarter-coordinate marginal or the number of exterior
rows alone does not suffice. For example, two fair bits and
a fair bit paired with a copy of itself have equal first-bit
marginals and different equality-event probabilities.
`ReaderMeasureSpace2752.md` already records the analogous
joint-law requirement for the installed completion.

### Port provenance

The historical merge `933f9ac3a2` has the issued-roots tip
`4bd0292a0b` and the measure tip `c4d804516f` as parents.
It is in `opus-g1-replay-main` at `7a34c2691`. That branch
adds the explicit `MemberTab` threading needed when
switching from a raw member table to the installed table.

The current bundle `c68442e888` does not contain the historical
merge commit, but already contains the same
`ReaderMeasureDestination2752`, `ReaderPopulation2752`,
`ReaderInstalledRunGrid2752`, and `Uniform2752NonceDirectCache`
file contents as `7a34c2691`. The older
`Uniform2752NonceMeasured` and `Uniform2752NonceReaderPopulation`
wrappers are absent. On the bundle,
`Uniform2752NonceCounted.countedPopulation` instead takes
`IssuedEvidence` directly, and
`remainingReaderHypotheses_of_spec` calls it on `S.back`.
The remaining task is a supplier proof on this newer interface.
Importing the historical merge wholesale would introduce
unrelated source reconciliation work without proving the
population identification.

### Seed-refined count and inverse-keep residuals

`ReaderSeededPopulation2752` at `723d816b1` supplies the
seed-refined count and ordered `Room` on one installed member
table. `seededPopulation` is a `ConcretePopulationSpec`, so
the downstream construction has a canonical `S.rows`,
`S.back`, and `S.readout`. This construction still takes the
desk family, direct data, owner inputs, menu, point owner,
and signer completeness as arguments.

Use the leaf map `tagLeaf (seededRecord a Q input) desks`
to construct `TagLeafProjection`. The leaf already replaces
the desk's selector with the selector from its tag record.
Taking the carry, coins, key, and adjusted desk from that
leaf gives exactly `seededPanels` after applying `panels`.
Thus the seed count and the concrete certificate constructor
can use the same physical panels.

`Uniform2752NonceInstalledPopulation2752` at `bb96733c3`
supplies `grid_population_residuals` on the rows of
`inverseOrdered a Q input d f policy`, with a `PoolReadout`
indexed by the same `back`. It uses `countedPopulation` for
the launch inequality, `WalkGates.drawCharge_at` for the
pointwise marker inequality, and an explicit
`LinkReadout.Experiments` for the chronological estimate.
The launch bound also takes the nonusable mass identity on
those same rows.

The two constructors use different definitions for member
data. The seeded constructor orders the posterior-adjusted,
column-pinned data with `pinnedOffers`. The inverse constructor
installs the tape policy, replaces `accepted` with `undoKeep`,
and orders the result with `offerInputs` and the paid reached
catalog. `seeded_population_ordered` proves idempotence under
`pinnedBase`, so it cannot by itself identify these rows or
their gates. A direct integration can retain the seeded data
and prove the inverse evidence on it, or use the inverse data
and establish `Room` and the seeded observation identities for
those resulting rows. Either route must give the launch,
marker, and chronological suppliers on the final `S.back` and
`S.readout`, and connect the chronological experiment to the
installed link event.

The inverse-data route can reuse the seeded count with
`f* = pinnedReads f`. Start from `seededPinnedData`, before
the final ordering. The inverse ordering then uses
`offerInputs input f*`, exactly the offers used by the
seeded `pinnedBase`. Ordering commutes with the tape-policy
update because it changes `cache` and `quarterExam` using
`row` and the owner inputs, while the tape policy changes
`release`. Use `roomWithTapePolicy` for that update. The next
two changes, `accepted` and the reached catalog, preserve
`plan.mask` and `plan.fixedTable` by the same projections
used in `winnerMask` and `winnerFixedTable`. Thus
`room_iff_of_columns` transports `Room` to the inverse rows.
The seeded proposal and observation counts depend on the
selector, tags, and panels, which this data update leaves
fixed. Build the population with the inverse rows and take
its own `back` and `readout` for the residual proofs. The
link cover and the physical tag comparison concern the new
gate on that population, since the tape policy can change
the gate even when the placed columns agree.

W23's `ConcretePopulationSpec.orderedEvidence` at `4af2dfd4e`
now supplies the issued, direct agreement, upper, and rank
fields when `S.d = inverseOrdered …`. Choose the W21
`seededInstalledRows` and its `seededMemberTab`. Set `d₀` to
`seededPinnedData` and `f₀` to `pinnedReads f`. Apply
`roomWithTapePolicyAndAccepted` with `d := d₀`,
`f := offerInputs input f₀`, and the `accepted` field of
`undoData a Q input (withTapePolicy d₀ policy) f₀`.
The old room premise is the seeded installed room, and the
conclusion is room for `inverseOrdered a Q input d₀ f₀ policy`.
Replace the installed rows' `d` and `orderedRoom` together
before calling `installedPopulation`. On the resulting `S`
the ordered-data equality is definitional, and
`S.orderedEvidence` then applies to its own readout.
On that same population `S.count` supplies `GridMass` at
`lostMass (F a Q input) (seededTags a Q input)`. Apply
`grid_population_residuals` with this mass and the same
`S.back` and `S.readout`. The only additional input for
the three residual bounds is the link inequality on that
population. This step does not need a second coupling to
transport the launch count or the pointwise marker charge.

The winner route has concrete seed suppliers. W21's
`seeded_winner_fields` at `5589af2de` preserves the seeded
row observations in `winnerSpec (pinnedReads f)`.
`seeded_winner_usable_tag` at `3dff122b3` supplies the
usable-tag premise on that population. W22's
`concreteDirectSpec_of_winner` at `d4156c32a` supplies issued
evidence and rank evidence on that winner's own readout.
With the chosen tape policy, `tapePolicyUpper` can supply the
upper rows on the winner constructor. W23's later link modules
separate the schedule, terminal target sets, and exception
cover from the inverse-specific launch packaging. They can
be specialized to the winner's physical suffix if the
installed schedule and verifier records agree on that suffix.
This route preserves the winner type used by W22's suffix
adapter. It still needs the actual classifier fee and mark,
the population transfer, and the installed link cover.

`ReaderLinkConcrete2752` at `7c690f684` gives a direct
aggregate bound on `S.linkedL leaf` and an equivalence with
the free-read exception at each usable row and column.
W23's `linkedL_empty` at `bea7ba055` shows that the free-read
exception is empty on the direct rows because the relevant
tree queries are fixed and nonfree. Its aggregate bound is
therefore insufficient to identify the terminal records for
the verifier. This leaves the terminal-witness proof open.
One route is to identify the fixed reads used by the actual
verifier witnesses. Another is to bound an event for those
reads on the same population. The consumer at `1a798dbc9`
takes the final aggregate bound directly on the full
installed population, including the spare coordinate.
For direct queries, the original member word is available
without an extra retention premise. Apply `DirectGate.read`
using `attachedExpanded`, `lastKeeps` for the destination
table, and `directFixed` for the compiled direct rows. This
identifies the word at the requested address. The verifier
proof still has to identify the addresses used by its
specific terminal witness.

W23's `LinkReadout.pool_bound` at `219000190` gives an
alternative bound on the actual last-table tuple through
`S.readout`. Its supplier must show that the chosen verifier
event implies `Profile.event = 1` on that tuple. The
`TableScan` construction at `35ac9eea9` suppresses repeated
requests while preserving first occurrences. For a link
exception the ordering comparison must use those first
occurrences. Later repeats do not supply that comparison.

### What can be transported by a population mean

The measure branch already provides more than normalization.
`Space.count_rows` converts weighted exterior mass to a count
on its own ticket rows. `discarded` identifies the unusable
count for its own prepared tags. `Common.physical_mean`
works for any score of its fine index and destination table.
`Direct.Placement.law` relates the mask and the uniform free
fibre on the same draw, under its retained-coordinate witness.
Its failure function uses `Owner.normalized R entry C`;
the bundle uses `paidBase (bank a Q) input`. The equality of
these decisions on the identified keys is one of the checks
needed for the pushforward.

A sufficient comparison for population-average obligations is
equality of the joint law of the observations used by their
scores. If every score factors through one shared observation,
apply the equality to the indicator or rational fee function
on that observation. The results are normalized means.
Multiplying both sides by the positive cardinality of the
*target* exterior–column population recovers its aggregate
inequalities. This step needs no equality of the two population
cardinalities. It does need the same constant discarded mass
and the same tag-weight and slot observations wherever they
occur on the right side.

The per-exterior `hKb` premise is different. A joint mean
identity alone provides its sum, and the target theorem
expects an inequality with the exterior fixed. On the
installed side use `WalkGates.drawCharge_at` with `CopyData`
for each target cell, as the conditional assembly already
does. Transporting an average back to each exterior would
require a separate conditional-law argument. Likewise
`grid_agreeStep_of_issued` uses the actual paired trial and
cannot be supplied by equality in distribution.

The bundle constructions above name the needed interfaces,
but they do not supply this joint identification or the
concrete opportunity families. Completing the closed
R.13.8.1 application requires those witnesses, or a
construction of the corresponding fields directly on one
installed draw. This note proves the conditional assembly
and identifies the remaining witnesses. It makes no claim of a
closed `GridBounds` on the concrete population.

### Installed request groups

At `d484da098`, `installed_grid_proposal_at_ask` identifies the visible key,
fee, and row at the same suffix index of the paid copy and tagged walk,
given `Copy.Matches`. A framed ask pays row 0. An unframed padding ask
pays row 6 even if cached. A subsequent cache hit pays row 0. On a
fresh unframed non-padding ask, the seed form pays row 6 and an ordinary
ask pays row 7. The desk's ordinary bid must use row 7 for this statement.

For the deep and quarter tests, fix a step and group installed draws by
the history, query, first unavailable input location, and submitted label.
The deep and quarter packet shapes are disjoint. On either group,
`HitDQ` is precisely equality of the retained label at that location
with the submitted label. Thus the count of that label in the group is
the numerator needed by `deep_count_of_label` or `quarter_count_of_label`.
Use the corresponding row charge as the atom bound. A full-word
histogram is one way to obtain this bound. The projected law from
`ReaderMeasureProof2752` §5.2(2) also suffices and permits the high bits
of a seed reply or the prepared lift table to be fixed.

`installedDeepWord` reads the seed or packet reply of the inverse-link
member, and `installedDeepWord_operand` relates it to the deep layer
actually used by the walk. Quarter zeros use the same word function at
row two. A refill that varies this word must change the member supplying
the layer. The seeded tag record carries the spliced table and the seed.
The conditioning for the label law must use the visible prefix and the
selected request, with a joint pushforward from the projected draw in
§5.2(2).

The selected input is unavailable at the tested ask. Since installed
grants persist as the history grows, `installed_release_hidden_on_prefix`
puts it outside the release set at every earlier step. The release rule
depends on the table through the salt queries of the recorded issues.
An admissible change must preserve those salt replies and the actual
issued payload at each reached sign. For an earlier deep read, there
are two cases to check separately. A read needing the changed location
as an input is skipped while it is unavailable. A read of that
location's own output must also be skipped, using the seed rule or
the unary and two-child closure of the actual release profile. At a
pair node this requires identifying the installed profile's cap with
the degree used by `kind` at that node. With these cases and the
other reached fresh replies fixed, `gridPaidCopy_replay_installed`
gives the common prefix up to the tested step.

For unary middle, the request is `(selected source, submitted label)`.
Its charge requires the source to be hidden, and its hit also requires
equality with the source's current label. `unary_opportunity_after_replay`
preserves the request and charge when the installed prefix replays and
the unary kind, selector, and hidden test agree on the changed draw.
`MData.ans_replay` can discharge an earlier middle answer once the paired
candidate lists and the words at unskipped candidates agree. The
remaining obligation is to realize these paired draws under a common
seed with the correct conditional mass, including when the replacement
changes the ready record or a prepared reply address.

The deep relocation now has a concrete inverse. `refillDeepTable`
changes one nonseed reply and moves dependent packets while preserving
the other retained labels. Refilling with the original word restores
the complete table. `refillDeepSeed` pairs the analogous table
permutation with an update of the seed array, which supplies the row-45
degree-35 case. `word_law_of_deep_relocation` and
`word_law_of_seed_relocation` give the atom bounds on classes closed
under these moves. The normalized key is preserved because the upper
chain and tree reads lie outside the deep family.

For the seeded decoder, use the changed seed and the relocated physical
table as inputs to the posterior. `realignAfterDeep` also relocates the
quarter words so the old and new zero-base coordinates agree. The
remaining paid-base comparison is equality of `rowDecisions` on the
two normalized tables. Once that equality holds, the unchanged top
carry and observed message words supply `kernel_congr_payload` for a
payload with the same salt words, secret, dummy message words, and
frame table. `decoded_fiber_congr_payload` then pairs the decoder
tickets exactly, including when the seed component changes. The
remaining replay checks are the reached sign and middle payloads, the
selected request after the move, and the relation between that ticket
pair and the shared installed grid.
