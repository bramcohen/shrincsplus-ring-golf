# A common finite measure for SignerLog.sub

## What to instantiate

The entry points below are Lean source pending validation. The
base 97915e250 defines SignerLog.sub with the 955d7e95 sign image.
The newer capped integration uses eb9d8170. The measure uses
SignerLog.sub symbolically and the owner replay is generic in its
entry and retry rule. This note makes no identification of the two
images or their execution paths. Recheck on the integration image.

| Input or conclusion | Module and declaration |
| --- | --- |
| Common retained footprint and its stability | ReaderMeasureFoot2752, Policy.kept and ReaderMeasureFootStable2752, Policy.freeze_eq |
| Four-family data and actual physical book | ReaderMeasureFamilies2752, Snapshot.data and ReaderMeasureFactory2752, Factory.direct |
| Stable matching and acceptance of unused chain positions | ReaderMeasureMatch2752, Factory.placement and ReaderMeasureAccept2752, Factory.chain_send |
| Common law from one frozen-record service function | ReaderMeasureLaw2752, Factory.law |
| Physical book, with the layer and service tree fixed before choosing the column | ReaderMeasureDirect2752, Direct.common |
| Partial injection from normalized coordinates to physical free addresses | ReaderMeasurePadding2752, Direct.Placement |
| Producer from an oracle computation of the free set | ReaderMeasureProducer2752, Direct.produce |
| Required retained coordinates in the original draw | ReaderMeasureKept2752, Kept |
| R4.rep, exterior and mask, uniform free fibres on one population | ReaderMeasurePlaced2752, Direct.Placement.law |
| Source to physical word identity for each approved match | ReaderMeasurePlaced2752, Direct.Placement.answer |
| Prepared tags and count of discarded rows | ReaderMeasureCount2752, prepared and discarded |
| Exchange at gridDestP for a test of the fine index and table | ReaderMeasureDestination2752, Common.physical_mean |
| Chain transport and free cells | ReaderMeasureFinite2752, source_value and ReaderMeasureChainFree2752, Data.moved_free |

For a placement p on m, use m.pad.book, p.routes.copies and
p.rows on exactly that book. The corresponding grid uses
m.pad.common. The denominator construction simply copies leaves.
Using another preparation with the same number of rows would
not justify transporting the tests.

Factory.law now supplies the book and both local stability tests.
Instantiate the policy and the service function on the snapshot.
The application still has to tie that service to the actual
examined records, prove that the chain reference has the intended
machine meaning and show that every required normalized coordinate
survives placement. For example, a procedure reading
all of D before returning the correct free set would give no
accepted matches. The unconditional free-fibre count would still
hold. A required source-to-table equality would have no proof
from that count alone. Use the acceptance criterion for each
required coordinate or construct the injection directly.

The PM comparison also needs an identification of the physical
table on D with the installed completion on this population.
Flatness of just the quarter tuple is insufficient. Two independent
fair bits and a fair first bit with the second fixed to zero
give the same first-bit count after normalization and different
joint laws. Keep the actual coins in the test. Neither an
installation law nor the menu variation estimate is a conclusion
of the measure lemmas.

## R4.rep

Uniform2752ReaderTagBlock.Block.matching already proves the induction
through decorated adaptive blocks. Uniform2752ReaderTagRoot.Root.mass
sums the private coins. Uniform2752ReaderTagLaw.mass identifies the
result with atom D k. Uniform2752ReaderTagSupport.Leaves.hu and full
supply exactly the positive usable support. The remaining step to
Represents is the **point probability of the actual key sampler**.
Marginal.projection is an equality of programs. A sampler with an
extra unused fair draw has the same probabilities and can have a
different query tree. We therefore prove Represents directly, without
requiring equality of programs for a reordered physical draw.

For a finite type A, classifier f : A → B and a : A let L be the
cardinality of the image and n the size of the fibre through a. In
Counter92.redraw_mean take the continuation pure and the reward the
indicator of a. At a layout u the filtered sum is one if f a = u
and zero otherwise. In the outer sum only f a survives. Thus the
probability is the nonnegative real cast of (1/n)/L. Both divisors
are positive, witnessed by a. Apply to unpackCoefficients.
For two independent samplers the probability of the pair (x,y) is
the product of the point masses by two singleton sums in the bind
expansion. Apply to original and avgKeys. The secret sampler has
mass 1/card SecretKey and tableDraw mass 1/card (D → Ans), by
probOutput_uniformSample using the tableSampler instance. Multiplying
gives precisely Root.point, hence atom by point_eq. Rewrite mass
and apply this identity for every source key. This works for every
choice of the positive coin draw and every decorated block tree.

## CM and FF on the same space

ReaderGridTransfer §6 specifies unnormalized fibres.
Uniform2752ReaderPhysicalFill and CoupledExchange supply the placement
and exchange operations. ReaderPMMarginal.all_blocks on the PM branch
takes a sum over independent assignments and tapes already in block
form. It does not derive the joint mass with the exterior. The missing
count is a change of grouping on one finite dependent sum.

Use a fine index i containing the exterior before suffix draw, secret
column j and all completion data outside the free set. More precisely
draw the non-suffix exterior a with mass p(a), then j uniformly, then
an auxiliary index l from a normalized kernel k(a,j). Put i=(a,j,l).
Let N(i) be the free cells on this index. Include only one copy of
each shared cell. Append an assignment w : N(i) → Ans and a suffix
d : Fin n → Ans, uniformly and independently. This gives leaf weight

    p(a) / card J * k(a,j,l) / (card (N(i) → Ans) * card (Fin n → Ans)).

Allow empty N and zero suffix length. No division by a class mass
occurs. In particular an unusable index may have empty free set.
Use the actual pre-tape schedule as a function at i. It cannot
depend on d or w. The physical table is fillFree O w. The exchange
identity follows from exchange_fill with that schedule.

For CM project to e=(a,d) and j. Sum first over w, leaving only
the suffix divisor. Sum l by kernel normalization. This gives
(p(a)/card (Fin n → Ans))/card J. Common data are evaluated on e
and the gate key on j. Usability requires that the source failure
mask descend to e. This is the record comparison in ReaderPhysicalLaw
§2, not a consequence of normalization.

For FF first fix i. Every pair w,d occurs exactly once, with weight
equal to the total at i divided by the displayed two cardinalities.
For a coarser class group the i with a given schedule, complement
and free set. Transport w along equality of free sets. The same
divisor factors out of this sum, giving the required unnormalized
mass even for an empty class. With Ans = BitVec 256 the product of
cardinalities is (2^256)^(card N+n). No exterior is fixed in this
second calculation. In particular fixing the suffix here would make
the requested conclusion false already for a single fair bit.

The remaining interface between these counts and R4 is a
weight-preserving reindexing to the decorated source tree, or its
weaker statement after summing over auxiliary copies. Recording it
explicitly prevents using unrelated equal-mass spaces for the tests.
The local construction must also show that unexamined assignments
are genuinely free and that service data descend to the designated
exterior.

ReaderMeasurePoint2752 proves product_point by the two singleton sums
and redraw_point by the indicator test, with generic classifier.

ReaderMeasureRep2752.sampler_point evaluates the actual key sampler.
represents and prepared_direct require no Marginal witness. As in
TagLaw, they take any decorated block tree and selector draw.

ReaderMeasureSpace2752.Space.draw gives a positive normalized draw
with Column the two actual 128-bit halves. group removes both uniform
coordinates while retaining the entire fine index.

ReaderMeasureCM2752.cm sums the actual Leaf weights at each exterior
and column. marginal_total normalizes the exterior probability vector.

ReaderMeasureFF2752.ff uses a dependent pair of the domain and its
assignment, so equality transports along the free-set equality.
The class predicate can select any union of entire fine indices.

## Keeping the same leaves for the source

Here is a way to avoid a second independent sample space in the
representation proof. Augment the exterior by unused dummy words.
Start with the decorated normalized source tree of TagLaw with
secret type Unit, retaining the raw table, coins and all decorations.
Draws over the layout image and over each layout fibre are normalized
by Root.split. A Block is normalized by summing its point statement
over all values. Thus Root.weight gives an early Draw. Its projection
to (raw, dummy source) has mass Root.point with the trivial secret.
Neither a sampled secret nor a physical completion is needed here.

Append the two halves, conditional auxiliaries, free assignment
and suffix by Space.draw. As a preliminary projection read the raw
and dummy source from early and use the actual key of the two halves.
The encoding is injective by key_lo and key_hi, hence bijective by
the cardinality computation. Group first by fine index, eliminate
auxiliaries by normalization and pick the unique column. This divides
the early point mass by card SecretKey, exactly Root.point at the
requested key. Transfer by sampler_point. This proves Represents
on the actual Leaf type before any identification of free words.

Now exchange dummy source words at the normalized copies of the
physical free positions with the free assignment. Keep all copies
on a shared cell synchronized. A sufficient local interface is a
weight-preserving permutation of leaves whose preliminary projection
after the permutation is the required source. For inverse placement
maps that are fixed by replacement on the free set the exchange is
its own inverse. Each changed normalized word and each free word
costs the same factor, and all dependent decoration weights must be
constant along that exchange. Thus the leaf price is unchanged.
Reindex the filtered source sum by the permutation to obtain the
same point probabilities. This proves the source claim with no
independence assumption between source and exterior. For usability
it suffices that the normalized failure decision before exchange is
column-independent and unchanged by the exchange. The service may
only use the permitted record projection of the augmented exterior.
Dummy words give no additional inputs to a gate.

For the concrete exchange it is enough to split a dummy table into
outside and inside coordinates by an equivalence, reindex inside by
the normalizing map, and swap the latter with w. When the map is
adaptive, require that the split and the non-word decorations are
unchanged by this replacement. This is a local stability obligation,
not an assumption of the distributional conclusion.

ReaderMeasureEarly2752 normalizes blocks, layout fibres and earlyDraw
using the layout equivalence and the pointwise block equation.

ReaderMeasureColumn2752 uses Seed.key_lo and key_hi for the actual
column encoding. Space.secret_mass retains any event on the early
index while fixing the secret, including the raw and dummy table.

ReaderMeasureSource2752.dummy_mass evaluates the preliminary projection
on Space.Leaf. source_rep transports it by any permutation preserving
leaf prices. The identity gives the unpermuted statement.

ReaderMeasurePhysical2752.Book specializes the same extension to
Physical.Data at SignerLog.sub.sizes. freeP is computed at the actual
secret. Site.install, Book.read, Book.after and Book.invariant identify
the installed table, assignment and destination on that space.

ReaderMeasureSwap2752.Copies gives the local read, replacement,
domain, price, locality and undo laws. Copies.twice saves displaced
words without casts by restricting a full assignment at the new
index. exchanged_rep applies the resulting permutation.

## CM for the actual LogRows mask

Use Uniform2752ReaderRowsLog with Calls D, indexed by the sign
image of SignerLog.sub. These rows are independent of the sampled
raw table and secret. Independence alone does not imply invariance
under changing source words. Here is the precise replacement test.

For two blocks at a fixed input allow equality or a common successful
partial record matched by both. Cylinders.select_of_success gives
the same selected output. Paid.separate excludes zero on *both*
blocks, including zeros with any other witness. This proves both
output and failure agreement. A singleton needs only reflexivity.
For a disabled row both its child projection and its W test are
empty independently of either block.

Hold the endpoint triples tau fixed. Start with the matching HT3
record or singleton. This gives equal rec3. At an enabled Step
the preceding output and tau determine the entire tag, including
the carry at its designated index. Apply the comparison above at
this tag. In order this gives equal top W and suffix input, equal
suffix W and branch input, and equal branch W and rec0. The same
induction works on default parents by the disabled case. Thus t in
Uo₀ agrees, including the default carry. At a clear owner require
equal exit-one status at that carry under the allowed replacement
of the normalized owner block. This is the only owner-local test.

Now UpperRow.mem_field and mem_leafField from the two Mask witness
files eliminate the counterfactual existential. Extensionality gives
equal top, suffix and branch finsets. A leaf survives precisely under
the three clearances and the owner W decision. Therefore the actual
productFail masks agree, including usable and strong. Apply at each
leaf using its dummy table as reference. The common exterior mask
reads that table only, with no secret key argument. Each deposited
table agrees with it by the preceding replacement test.

The abstract Calls.ownerExitOne is a free predicate. No theorem
can infer stability of that predicate from the upper cylinders alone.
For example let it test whether the first word of a nonempty owner
block is zero. With identical upper blocks and all upper zero tests
false, replacing that word by one changes leaf membership. The actual
isolated trace proof must identify the locally permitted replacements
or supply the exit-one equivalence.

ReaderMeasureCylinder2752.Step.preserve requires the cylinder link
only at the actual enabled tag. It compares both the all-witness
decision and the carried record for the child.

ReaderMeasureDescent2752.Replacement follows Calls D through rec3,
the three paid rows and rec0. Only a clear owner requires the local
exit equivalence, at the carry computed on the reference table.

ReaderMeasureMask2752.Replacement.same_failure gives equality of all
four actual productFail components across the two source keys.

ReaderMeasureJoint2752.joint gives R4.rep, CM mass, common mask
and FF mass with one Book. LocalRows consists of the endpoint,
matching cylinder and clear-owner tests on each replaced table.
The theorem does not construct the site data or the replacement law.

## Physical gate, common service and actual destination

Reindex the four families of Physical.Data by the opening function
on history entries. Rebuild UData at the smaller size by changing
only uavail to precompose with the same annotation. Precompose
zavail and hid identically. At indices 0, 1, 2, 3 the resulting
fams4 entries are definitionally the four replayed families. Thus
the other-rule identity and placement for every free assignment
give a ReaderGateP at that very assignment. It has Δ equal to the
site layer and sk equal to the two-half encoding. This step uses
Site.install, with no per-address assumptions on the sampled words.

For the common preparation take the site data, plan, options and
opening as functions of the early index, leaving only the genuine
table dependent on the two halves and remaining auxiliary choices.
Then the service layer, raw suffix tree and labeling are independent
of both. Specialize the actual first-read schedule sched to this
layer, its N0 with N1 of the replayed families, the common tree,
Desk.labels and the encoded key. Its domain is definitionally freeP.
It is chosen before the suffix or assignment. Thus gridDestP on
that gate unfolds to destFull on exactly the schedule in Book.after.
The resulting equality holds on the whole table, hence on D.
For this pointwise identity auxiliary completions for other columns
can be arbitrary. In the common-grid law each column uses its own
conditional completion kernel, as in ReaderGridTransfer §4.
The source permutation must also keep the column and raw table so
that the source key used for R4 agrees with the gate key and raw
table. These equalities are additional local checks on the exchange.

ReaderMeasureGate2752.Site.gate uses the four reindexed families
at every free assignment. gate_families identifies its family vector
with the replayed one independently of the assignment.

ReaderMeasureSchedule2752.Book.grid_fill rewrites the actual gridDestP
at the selected column into the filled destination on all queries.
The schedule parameter now comes from sched on the layer and tree.

ReaderMeasureGrid2752.Common constructs a full row indexed by one
early draw, one suffix and column-dependent completion functions.
hΔ, hk and destination now have no gate identification hypotheses.
The Grid type is an index. A probability calculation need only
integrate the selected column, not sample the product of all columns.

## One denominator and a reference column

The common grid needs no separate denominator for each conditional
completion. Use a single positive integer L clearing all leaf weights
and make count(b)=L μ(b) copies of leaf b. Form the finite type X of
these copies. The sum of the counts is L. At each fixed exterior e,
the copies in column j have cardinality L p(e)/M by CM. It follows
that these types are equipotent for all j, including at zero mass.

For each e use the column (0,0) as reference. Put Ω equal to the
dependent sum over e of its reference copies. Reindex that reference
fibre to the fibre at j using any equivalence of equal cardinalities.
For every j this gives an equivalence Ω to all copies of column j,
preserving exterior. In particular Ω × Column is equivalent to X.
Keep the common suffix, labeling, service and tree of e, using the
reindexed copy to supply each column's auxiliary data and free words.
The gate and destination equations above apply literally at that copy.

For a rational leaf statistic f, sum f over Ω and both halves. The
bijection gives the sum over X, hence L times the weighted leaf sum.
Apply this also to the constant one, or use cardinalities to see that
card Ω times M equals L. Dividing gives precisely gridMean. This
handles arbitrary joint tests of source and destination, and does
not condition the free-fibre argument on the exterior.
In particular the same construction carries all CM projections and
the FF test to ordinary uniform row indices.

ReaderMeasureInteger2752 clears the product of denominators once.
integral gives every rational statistic and count_event every
event on the resulting Population.

ReaderMeasureRows2752.Space.Rows uses one copy fibre at the reference
column for each exterior. location gives both projections of each
cell and row_sum proves the total for any rational statistic.

ReaderMeasureMean2752.Space.mean gives the exact gridMean identity.
Common.cell_layer, cell_key and cell_destination give the actual
gate and gridDestP equations on this uniform population.

## Counting the discarded rows

For any predicate on the exterior, apply row_sum to its zero-one
indicator. location removes the column dependence, so the left side
is the number of matching rows times card Column. By rows_card the
coefficient on the right is card Rows times card Column. Cancel
card Column, which is positive. For the predicate take the negation
of usable at exteriorMask. common_usable identifies its weighted
leaf sum with ReaderCharge.lostMass exactly, since Leaves.tags
preserves the underlying leaf keys and prices. This is the count
field in GridBounds with Us determined by the exterior. For those
same tags exchanged_rep gives rep and the two implications about
live keys follow from Leaves.hu and Leaves.full.

ReaderMeasureCount2752.discarded and prepared use the same tags.
The selected free assignment and auxiliary choices are integrated
in the leaf mass, without conditioning on usability.

## Discharging the owner test by finite first returns

Use ReaderOwnerPrepared2752 at baeca551b for the statement of Hit
and FirstOne. Keep its RetryCut predicate as a parameter R(t,k)
until the owner branch is integrated. Take the same stop PCs 0x8ce8
and 0x136c, the actual SignerLog.image and the three resume PCs.
The observer is KeygenPath.selfRunUntil, recording state and steps.

For any image, stop, state s, hash h and length n, Prefix to t at n
is equivalent to observe n s = (t,n). Forward use k=0 in Prefix.
Conversely induct on n. At zero the state is unchanged. At n+1
the machine cannot already be stopped, have no instruction, fail
the ordinary step, or take an invalid ECALL, since each returns
zero steps. For an ordinary step or valid hash step to u the one
step Prefix at k=n identifies observe n u with (t,n), by cancelling
one on step counts. Apply induction and prepend the step. Thus
this Prefix, despite its universal quantification over all longer
runs, needs no post-return hash agreements.

Compare two hashes on the queries on the reference side at each
fuel up to i. Induction on the OracleComp tree preserves the answer
at the current query and recurses on the identical branch. This
proves observation agreement through i. Hence every Hit and every
retry exclusion at those lengths is equivalent, by the bounded
Prefix criterion. A first successful return at i transfers at the
same i. This needs no uniform bound on the exit time.

For an active normalized owner take its finite successful reference
witness and keep the queried row letters through that witness fixed.
Then its exit-one status remains true. For a fully fixed inactive
block reflexivity suffices. More generally for the inactive case
it suffices to preserve all observed prefixes of the reference
computation: any proposed finite success on the other side would
transfer back at that length. Never infer failure from a single
unsuccessful finite prefix. This also handles a divergent reference
run. For the leaf table extension by zero, agreement on a query
requires equality only at the corresponding in-row coordinate.
The resulting criterion supplies Replacement.owner when Calls is
instantiated by this normalized first-return predicate.

ReaderMeasurePrefix2752.exact_prefix and prefix_iff eliminate the
universal tail from the existing Prefix, on any image and stop.

ReaderMeasureReturn2752.first_iff transfers the first return for
sub.image .sign with an arbitrary retry predicate. The comparison
is semantic in the image. Base 97915e250 still has the earlier
SignerLog image, so this is not a reachability assertion about
an instruction offset on that base. Use the capped image for
identification with the R3o witness.

ReaderMeasureOwner2752.normalized retains the four upper call
projections, using the first return on the zero-extended block for
ownerExitOne. exit_eq now needs only the observed row letters.
The normalized start and retry predicates are explicit parameters.

## A coordinate system for implementing Copies

A convenient sufficient condition for the local replacement laws is
a decomposition of the fine index into a context r and dummy words
on N(r). Include in r all nonvarying data, the column, the raw table,
the routing and all outside values. The forward map extracts the
normalized copies in their physical order. Its inverse puts them
back in normalized order. Require the price to depend only on r.
Require the computed free set and column to be respectively N(r)
and the column read from r. These are equalities on fine indices,
before any suffix or free draw.

For an assignment f on queries define put by retaining r and inserting
the restriction of f to N(r). Define old on N(r) by reading the dummy
words, with zero elsewhere. Reading back, preserving the domain,
price and column and undoing replacement are the two inverse laws.
Locality is extensionality on N(r). In particular the secret of the
R4 key after exchange is exactly the secret of the current gate.
The raw table is preserved whenever it is a function of r. To
prove the local replacement tests one may now work at fixed r and
vary only its dummy words. The real free assignment becomes the
normalized source on these cells, while the old values cost no
extra probability. No ordering of classes after the exchange
enters this proof.

For a family of charts at the same physical book, establish the
endpoint equalities and common upper cylinders at two values of
the dummy words of one chart. At each clear owner, exhibit Fixed
for the pair of zero-extended blocks at the reference carry.
Apply exit_eq and the mask induction. This discharges LocalRows
for the chart exchange without comparing secret keys or post-swap
service histories.

ReaderMeasureSplit2752.Split.copies implements the replacement laws
by equivalence. context and same_column are explicit on its permutation.

ReaderMeasureContext2752 supplies LocalRows for normalized Calls
from Examined on equal contexts. same_key compares the actual gate
and projected source. same_raw requires that the raw table is part
of the fixed context.

## Implementing the exchange without an assumed chart

There is a direct alternative when the normalized source is the
whole uniform assignment, using Block.finish at the root. Draw the
record randomizers as independent private inputs before the table.
A finite family of rational conditional kernels can always use
such inputs by clearing denominators at all possible conditioning
values and selecting from the resulting equal-sized arrays. In
the actual book, use a uniform auxiliary array of spare letters on
a fixed finite set J. Spare letters allow for free physical cells
that have no normalized copy in D. All other independent choices
may be stored in the early coin.

A slot is either a D cell or a spare J cell. At fine index i use
partial maps from slots to physical queries and back, inverse on
their support. Require the domain on the physical side to equal
the computed free set. Mark every slot mapping to a query as
replaceable. Given f, replace each marked slot by f at its matched
query. Leave all other slots unchanged and keep the raw table,
coin and column literally unchanged. The price is unchanged by
construction because the source table and the spare array are
both uniform. The remaining routing condition is that replacing
marked slots leaves both maps unchanged. The domain equality
then gives stability of the computed free set.

Look up the displaced word by the inverse map, with zero off the
domain. Reading a replaced slot gives f by the two inverse laws.
Performing the replacement again using displaced words restores
all slots: on marked slots by inverse lookup, on every other slot
by the identity update. Thus the direct construction proves all
Copies laws, with no price, undo, permutation or cardinality
assumptions. It gives the source readback at every matched D
cell and equality off the matched cells. Compare this pair of
tables by the examined-letter test. Slot matching is one-to-one:
a normalized location shared by several uses is matched only
once. The service must still use just the permitted projection.

ReaderMeasurePairing2752 proves lookup, restoration and locality
for any partially matched array. Unmatched letters are preserved.

ReaderMeasureDirect2752 takes the full uniform source block
and one spare array. Refilling both preserves the fine price
definitionally, even when the set of free addresses depends on
the contents.

ReaderMeasureRoutes2752 realizes Copies from matching the actual
free set and preserving that matching under its own writes.

ReaderMeasureReadback2752 proves raw, key, matched physical
answer and untouched source identities for this projection.
The Routes.rows theorem in ReaderMeasureContext2752 supplies the local premise of joint.

## One-sided support test and first retry

For a fixed fine index put K(d) iff the matching leaves source
slot d alone. Run only the original table x. To check each
endpoint keep its three input coordinates. For HT3 and for
each upper call at its actual present tag, either keep the
block or exhibit a successful record matching x all of whose
some positions lie in K. A missing tag requires no test. The
existing cylinder comparison follows for every y agreeing on
K by rewriting only those some positions. This also handles
a failed block by retaining its entire input.

For a clear owner define Live(h,i) to mean that strictly before
i there is neither a hit nor an R event on a prefix. Require
retention of the row letters queried through i only when
Live(h,i), including i itself. No information beyond a retry
is needed, even in a run that never hits. For every i, strong
induction gives Live(h,i) iff Live(g,i). Indeed at a live later
index every smaller index is live on the same side. By the
induction hypothesis the earlier index is live on the original
side, so its read agreement transfers both the hit and every
retry-prefix test in either direction. Equivalently one can
compare candidate first hits directly. For a first hit on g,
induct up to that hit to recover liveness on h. For a first
hit on h the read agreement is already available through it.
Thus first is unchanged. This proves Replacement directly
with a weaker owner premise than the earlier Fixed test.
Neither the second table nor its eventual outcomes occur
in any of these support checks.

ReaderMeasureLive2752 proves liveness backwards and first-hit
equivalence with agreement required only at original live indices.

ReaderMeasureSupport2752 converts a one-sided retained record
at the original tag to the two-sided comparison.

ReaderMeasureKept2752 combines both one-sided tests. Apply
Direct.Routes.local_rows as the final argument of joint with
Owner.normalized R entry C and the direct projection.

## Completing the partial source placement with finite spares

Query has unbounded block count. For any Direct book m form U,
the union over its finite fine indices i of the finite free sets
N(i). Enlarge the auxiliary array J by a disjoint summand indexed
by U. All original data and the genuine table ignore this new
summand. Erasing it recovers an original index i. In particular
the computed free set at an enlarged index is still N(i), with
no recursion in the definition of U.

The producer supplies a partial injection f from source coordinates
to physical queries at i, with range contained in N(i). Define
the completed send map on D + (J + U) by f on D, none on J, and
on U send q to q iff q belongs to N(i) and is absent from the
range of f. Its nonempty fibres are singletons by injectivity,
disjointness and subtype extensionality. Its range is exactly
N(i) by cases on membership in the range of f. The inverse slot
map is classical choice from nonempty fibres, none elsewhere.
Both maps are functions only of f and N(i).

After writing a physical assignment through this matching, erasing
the extra summand leaves the old J intact and changes D only at
positions where f is defined. Thus the sole stability check is
that at the same raw, coin, column and old J, changing just those
D letters preserves f and N. The completed matching is then
unchanged. The Kept test uses just the original undefined positions
of f. This gives Routes and local_rows without asking for a spare
bound, a surjectivity lemma for source coordinates, or any condition
on a table containing the extra spare words.

ReaderMeasurePartial2752 constructs the inverse of a partial
injection and the completed injection on the enlarged array.

ReaderMeasureRange2752 proves that the completed slot map
is present precisely on the prescribed free set.

ReaderMeasurePadding2752 defines the finite pool, the enlarged
book and its erasure. The actual site and free set agree by
definition. The range proof now unpacks the existential before
splitting the sum index.

ReaderMeasureCompletion2752 proves completed matching stability
and supplies Routes from the partial placement on the original book.

ReaderMeasurePlaced2752 is the entry point. Placement.law gives
R4.rep, CM and FF at once. Placement.answer identifies matched
coordinates. The only extra mask check is Kept on the original
book. The construction does not assert that a particular producer
already supplies the required physical records.

## FF at the grid interface

Let G(i,T) be any rational test of the pre-assignment fine index
and a full physical table. Evaluate it in each copied grid cell
on gridDestP. Replace that address function pointwise by
destFull of the cell schedule, cell table and realized suffix,
using cell_destination and Book.after in reverse. Apply Space.mean
to this composite leaf function. Now Book.invariant removes the
exchange. The result is the weighted sum of G(i,T) for the original
physical tables. This includes a restriction to D, the old private
coin, a chosen column or a test of the exterior mask before suffix
draw. No test on the original suffix or w is allowed as a separate
input to G in this last step. There is no averaging over fresh coins
and no PM assumption. On the right only the pre-exchange physical
marginal remains to be provided by PM.

ReaderMeasureDestination2752.Common.physical_mean performs
the exchange at gridDestP for arbitrary rational tests of this form.

The two-sided Routes.rows adapter is now in ReaderMeasureContext2752
with the optional split-coordinate proofs. ReaderMeasurePlaced2752
uses only the one-sided path. This removes 155 source lines from
that path including the two optional modules. The prefix proof
now states the invalid-call test and step arithmetic explicitly.

## Producing a stable placement by replay

A concrete way to discharge stability uses a deterministic oracle
procedure. Its public input is the fine index with the source array
zeroed, retaining the raw table, coin, column and auxiliary words.
It reads the source array extended by zero and returns N and a
proposed partial map u from D to physical addresses. Require that
the returned N be the site's computed free set on every input.
The proposal itself need not be injective.

Keep a proposed correspondence d ↦ q precisely when d was not
read, q is in the returned N, and d is the unique preimage of q
under the proposal. A repeated use of d poses no problem. Distinct
source slots proposing the same address both lose the correspondence.
An application requiring either readback must therefore show uniqueness.
Unclaimed addresses will receive independent spare words. This alone
does not prove any required physical readback at rejected proposals.

The resulting map is injective on defined slots and takes values
in N. Change the source only at defined slots. Every original query
is unchanged, off D by zero extension and on D by the read guard.
Induct over the oracle procedure. The next query is the same, then
its answer is the same, hence the induction applies to the identical
continuation. Thus both the response and the whole read list are
unchanged. The free set and all three guards are consequently stable.
This is exactly Placement.stable. For the mask it suffices to apply
Kept to any subset of the undefined positions, in particular the
observed positions. This argument needs no replay on a second input
as a premise.

ReaderMeasureProposal2752 gives the exact acceptance criterion,
injectivity and exclusion of all reads.

ReaderMeasureProcedure2752 proves both output and trace
invariance, hence stability of the guarded proposal.

ReaderMeasureProducer2752.Direct.produce converts a free-set
computation on the source oracle to Placement. protected_read
and readback give the two local coordinate tests for this producer.

## Chain complement stability from actual ordered queries

The reads field of an abstract Sched does not suffice to freeze
the permutation using only distinguished words. Take two steps,
a spare cell v in class zero and two class-one cells a,b. Choose
the second true address to be a or b according to the value at v.
The reads field holds but varying v changes the swap. Use instead
the ordered-program construction of Uniform2752ReaderProgram.

On the final placed table every classified query q in the trace
has answer x(d0 j), where cls q = some j. Indeed q occurs at some
index k in the filtered trace. ordered_get gives j = k, the length
hypothesis gives k < n, and placed_tp gives that very answer.
For two normalized tables agree on the distinguished words and
on unclassified queries of the first placed trace. Induct on the
oracle program with the invariant that classified queries of each
remaining trace have their prescribed answers. At a query the head
is common. For a classified head compare both answers with the
distinguished word. Otherwise placed_off and the unclassified
hypothesis give equality. Continue in the identical branch. Hence
the placed traces, including all true addresses, agree.

For a query in class k < n the only step that can change it is k.
Stable after k and placed_off before k reduce its final value to
the original value at swap(tp k final,d0 k) q. The address at step
k is the final one by reads and stability of earlier classes.
The swap stays in class k, since both endpoints do. Use this swap
on every such class and identity elsewhere. The result is an
involution, fixed across the two runs by trace equality. In
particular it bijects the source complement of d0 with the
physical complement of the true address in each class. This gives
the unique proposal on chain complements, including the displaced
true location, from one-sided data.

ReaderMeasureOrdered2752 proves the feed invariant and the
synchronous trace comparison.

ReaderMeasurePermutation2752 constructs the involution and proves
the complement and distinguished-coordinate equations.

ReaderMeasureMove2752 proves placed_value on every cell including
the displaced location and cells outside the schedule.

ReaderMeasureChain2752 proves trace_eq and stable for ofProgram.
Only distinguished positions and unclassified reads of the first
placed run have to agree.

## The four-layer finite domain

Apply the chain result to PlaceLayers.allSched sk, which is
ofGood on allTrees sk by good_all. The involution preserves D
whenever D contains Bank.book. Indeed a classified packet is in
the bank by actualUpper.parsed and Bank.included. Every swap is
internal to its class, and unclassified addresses stay fixed.
Restrict the involution by pairing its value with this containment
proof in both directions. Subtype extensionality proves both
inverses. Extend the normalized array with the fixed outside
table first. Agreement on the distinguished words and on the
unclassified reads in the first placed trace gives equality of
the restrictions by the full trace result. For any run domain
covered by D use Physical.placed_extension and extend_in at the
input and output. This identifies each value of the existing
finiteSchedule with the source at the restricted permutation,
pointwise, even when different letters have equal values.
The statement is about the ideal chain program. Its correspondence
to executed instruction traces is a separate machine obligation.

ReaderMeasureLayers2752 specializes stability to allTrees and
restricts the address involution to D for Bank.book ⊆ D.

ReaderMeasureFinite2752.finite_value and source_value identify
the pointwise map in both directions for Physical.finiteSchedule.

## Identifying physical free chain cells

For Data d, any site plan, opening and column, a query in
d.domain.chain belongs to d.free iff it fails d.U.phys. Indeed
it is in the upper cells by mem_upper. Family 3 decodes it at
its own address. gateAt_of_decode and d.disjoint fix the gated
cell uniquely, also after replay since decoding does not change.
By d.gd the deep decoder misses and the query is not a secret
form, hence cannot be Gen. Thus neither deep freedom nor the
Gen filter changes the gate decision. On chain cells Presc
reduces exactly to phys.

Take d.domain.chain to be the classified addresses of allSched,
and at class k let phys mean equality with the actual placed
true packet at k. For k < total the induced permutation stays in
that class. Combining the characterization with complement shows
that the moved address is physically free iff the source is not
d0 k. Thus a proposal using this permutation on chain classes
passes the free-address guard precisely at the required slots.
Its uniqueness follows from the involution. Other families must
use disjoint ranges if combined in the same proposal.

ReaderMeasureGateFree2752 proves free_gate for any selected gate,
free_upper for the entire upper family and free_chain for its
chain packets.

ReaderMeasureChainFree2752.moved_free applies this gate test
to the allSched permutation assuming the two per-class fields,
membership of the class in the chain domain and identification
of phys with the true packet.

## Computing the common retained record

Fix the actual Calls and owner entry and retry predicates. Form a set
K(x) of source coordinates, defined before the column. It contains
any specified additional fixed coordinates, all endpoints at levels
below four and the following observations.

For a cylinder system on the current block v, retain coordinate j
if every successful record matching v has a word at j. On failure
this retains the whole block. On success common identifies any two
matching records, since their common positions agree with v. Hence
this retains precisely the defined positions of the unique record.
If y agrees there, that same record matches y. Uniqueness on y
then proves the retained predicates equal. For a failed block use
equality on the whole block. Apply this rule to HT3 and to each
present tag at HT2 through HT0. At absent tags no positions are
needed for the mask. Extra service requirements can be retained
separately.

For each clear owner retain exactly the row positions read at live
indices, as in the first-retry argument. This proves Kept for K(x)
by construction. For y agreeing on K(x), Kept.replace supplies
equal previous records, hence equal tags by equal endpoints. Thus
the same upper coordinates are retained. Clearance and carry also
agree. For each clear owner the states at entry agree. At every
original live index the extended tables agree on its query list.
Every smaller index is live, so prefix replay preserves all earlier
hits and retry tests. This proves forward liveness. The earlier
live_back gives reverse liveness. Query-list replay now identifies
the retained row positions in both directions. Consequently K(y)
equals K(x), including when no call returns.

Freeze the record as the partial table which stores x(d) at d in
K(x) and none elsewhere. Keeping the original support therefore
preserves the entire partial table. This avoids assuming stability
of a data-dependent set or a second execution.

ReaderMeasureNeed2752 derives upper retention and its stability
from common, including failed and absent cases.

ReaderMeasureOwnerNeed2752 identifies all live indices in both
directions and preserves the exact set of observed row positions.

ReaderMeasureFoot2752.Policy.foot is computed from the four
upper levels, live owner queries, endpoints and optional fixed
coordinates. Policy.kept works for any larger set.

ReaderMeasureFootStable2752 proves Policy.stable and freeze_eq.
The entire partial table is invariant under off-record writes.

## The physical producer

The exterior takes the raw table r, private coin, and frozen
partial table. Protect additionally every distinguished address
of allSched at reference key zero. For the chain interpreter fill
missing positions by zero and install r at the reference indexed
coefficient requests. These requests are in the bank. Run the
four-layer permutation on this table. Its true addresses and
the value at each true address are determined before the column.
At a classified address q of class k take phys to mean equality
with the true address and liveLab to be liveOp at the true
address. This proves PhysLive by substitution. Put the placed
answer into W on chain addresses and the retained tree reply
elsewhere. Use actualUpper for the domain. Use the examined
middle lists of ReaderCandidates to obtain all four middle
invariants, the quarter and recorded tables from the retained
site data, and the annotated service functions at this record.
Attach the physical gates to the service plan as usual.

Let the extra independent array be indexed by D. At the selected
column install the raw table at its actual seed, over the ordinary
genuine replies assembled from the extra array and retained lifts.
Extend by zero outside D. read_installed then recovers r on those
addresses. The layer, annotated service and tree depend only on
the exterior. The genuine replies may also use the column.

Compose the finite chain involution with the record's rebase
permutation on D. For a source d use the image exactly if d is
unprotected and the image lies in the physical free set. This is
an injection. For a rebase fixing classified packets the moved_free
theorem identifies the free guard on each chain class. More
generally the exact guard is decidable on the finite domain.
Keeping the rejected slots implies agreement on the footprint,
so freeze_eq proves that the entire exterior record, composed
map and computed free set are unchanged. This derives Placement
and Kept with no relational hypothesis on the producer. Complete
the matching by the finite padding construction. The readback
and common law apply to this very book.

The record constructor receives application data on the frozen
table, including examined lists, deep service data, retained
replies, the rebase and availability functions. These inputs
carry their own local meaning. The argument does not establish
the PM law for arbitrary choices of them, or authorize the
service to use the raw table as a public observation.

ReaderMeasureRecord2752 forms the protected indexed reference
and recovers the raw table at every column by gather_at.

ReaderMeasureFamilies2752 builds Physical.Data. Examined supplies
the four middle facts, and the upper live equality is substitution
at the actual true packet.

ReaderMeasureFactory2752 supplies Direct with the installed
column and the four families. Factory.raw reads back the initial
raw table at the genuine indexed requests.

ReaderMeasureMatch2752.Factory.placement and Factory.kept
discharge both matching obligations from the same snapshot.

ReaderMeasureAccept2752 separates the reference chain key from
the destination column. chain_send derives each unprotected
chain match when the rebase fixes its moved address.

## Cost scan of the counting proofs

None of the original 21 modules uses a decision procedure to
enumerate a layout, column, row, tape, or physical assignment.
All four proof-time decide calls are comparisons with four.
The only fin_cases is on the four families. Sums are regrouped
by Fintype lemmas, never evaluated. The residual risk is arithmetic
normalization in the presence of large cardinality expressions,
not the size of an enumerated domain.

For a nonzero rational h cancel h times (x/h) directly. In the
tape calculation write x/(h t) as (x/t)/h first. The same identity
with h as the last denominator removes the fibre cardinality in
the layout sum. For the grid divide h times the whole sum by h.
Reassociate products for the two integer-count identities. For
the key sampler rearrange reciprocals using only the four scalar
parameters L, n, S and Y. The identity
(1/n/L) ((1/S)(1/Y)) = (1/(L n S))(1/Y)
uses no nonzero assumptions on L and n in a totalized field.
This keeps the coefficient image and the large finite sums out
of the normalization procedure.

The first 21 modules now contain zero field_simp and zero ring
calls. The scalar point identity is isolated in TagLaw.scalar_point.
This is a static cost reduction. Peak memory and kernel times
remain to be measured in the queue.
