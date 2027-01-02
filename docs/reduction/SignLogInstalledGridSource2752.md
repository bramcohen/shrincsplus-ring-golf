# Installed source, domain and column placement at 2,752 bytes

This is the paper construction for inputs 3–6 of the installed grid.
Use Template.realize in [Carrier](../../src/SignLogInstalledGridCarrier2752.lean)
directly. Background.template is a sufficient special case and imposes
an extra equality on the genuine sites that this construction avoids.

## 4 and 5. Choose the scope before the masks

Take D = scope a extra from [Scope](../../src/SignLogInstalledGridScope2752.lean).
Include in extra the union over sk of the footprints of counted a sk,
the padding request 255, all frame and salt packets, all coefficient
and extension addresses for every candidate, all deep packets, and the
whole upper, menu, owner, draw, root and key blocks, including inactive
addresses, original locations and both ends of every change of base.
Include the local first-pass blocks even when no global execution
reaches them. For the packet part one can simply include all legal
packets of the finitely many block lengths in those families. This is
finite by finite word width. The remaining footprints are finite trees
with finite branching and a finite union over secrets. This choice
precedes layoutDeep and imposes no fixed point on its definition.
scope_log and scope_honest give
the log and success inclusions. Use scope_extra for counted and the
other blocks. Use installationSeed, installationSeed_ok and
scope_request directly. The column key has the prescribed high half
by key_hi. The salt address uses its low half.

## 3. Law, mass and tags

Take J = RawTable × SecretKey × Tables D, keys = avgKeys nu (original D).
Take Z = J and the identity projection. Set M = 2^256. At (r,k,y) give
the leaf weight

    rawMass unpackCoefficients r / (M · M^|D|).

Indeed installedDraw chooses the layout first and then the raw table
in its fibre, giving the raw_mean marginal. Experiment.original chooses
a uniform secret followed by tableDraw D, uniform on all M^|D| functions.
Multiplication gives exactly Represents after embedding the nonnegative
rationals. It is important to keep the originals at overwritten sites.

Use F = productFail (L2752 D) (W2752 Ut Us Ub Uo). Take the rows of
[Upper law §4](Uniform2754WorkerThreeUpperLaw.md) with the common
zero sets over all witnesses, no key-of-origin test and a default
disabled input. The enabled flag and local input are determined by the
higher records. For a fixed old table the local replacement misses
these records, by Classes.hoff and the higher-set identities. A zero
in an enabled upper block outside short and stops contradicts the
successful first pass at that same input. At the owner the isolated
pass instead gives exitOne. The first-pass estimates must be for each
fixed input and old table, including the default carry. Pulling a
block predicate back to a larger block multiplies both counts by the
same number of unused completions. Hence the [LocalRows construction](Uniform2754WorkerThreeLocalRows.md)
supplies the four families UpperFacts and OwnerFacts required by
[law_of_facts](../../src/Uniform2752MaskFirstFacts.lean). This invokes
the paper loss and isolated-machine arguments. In Lean the four facts
still have to be supplied. The law does not follow from Represents.

Set live to usable on the positive support. A tag contains the source
key and the preparation of [Machine reader §3.1](Uniform2754WorkerThreeMachineReader.md),
including unused originals, player coins, high salt words and the
specified selector. Use its actual conditional support and multiply
the conditional probabilities by the source weight. Summing over that
support gives tag_mass. Keep starts, options and fair service tape
outside the tag when pricing. For the installed draw use an additional
independent uniform finite index to realize these conditional kernels
in order. Clear denominators across all nonempty fibres at each stage,
using intervals of lengths equal to the scaled masses. Add a default
on zero-weight fibres. Thus one common R suffices, and a selector
chosen before the option retains exactly that order. Player coins can
be taken from coinAt, disintegrating the other choices also at these
coins since they are independent of the source. No law is conditioned
on success of all messages.

## 6. One template, many genuine placements

For a row sample the conditional preparation just described at its
ticket. The independent Pool raw ticket and table are comparison
coordinates for originalAt. Do not force the record to equal that
independent table. Instead construct G : Template on the eligible
rows as follows. Use [Deep read §2](Uniform2754WorkerThreeDeepRead.md),
[Physical menu §3](Uniform2754WorkerThreePhysicalMenu.md) and
[Upper law §§2–3](Uniform2754WorkerThreeUpperLaw.md) in forward
sampling order to describe the joint distribution. Disintegration
at the source ticket gives exactly this joint distribution after
summing over tickets.

* Keep the selected upper chains by index, both tip calls when there
  are two, all recorded examinations, the key replies and the local
  status records. Keep whole singleton blocks. Use the common HT3
  pair for pk and both marks, with the fixed default on no return.
  Take the suffix tree of [Reader service §1](ReaderService2752.md)
  at this pk and the actual player coins. Insert the sign padding
  but omit the four reader-only prefix asks.
* Specialize at the realized starts and options. Take the label
  index K = Empty and its unique label function. Recompute releases
  by annotating each earlier issue in the history with opening at
  its message. For sign, adjoin the current opening first. Thus
  external grant can be false. The internal release test uses the
  extended ticket set, even for a past absent response. This is the
  recomputing version of [Reader service §2](ReaderService2752.md).
  Missing or invalid records give the prescribed absent response.
  At a supported active issue use the field rule of Deep read §5.
  The rule uses no realized suffix tape. In commonPack the external
  visible argument is unique and the recomputed sets equal the
  updated sets of the explicit-grant implementation at every prefix.
* Put siteOK true everywhere. Complete the extra deep sites, including
  unused positions, in descending row and degree order with independent
  projected values U and independent full-word decoders in each fibre.
  Use the actual sampled U,D at the physical sites. This extension
  is invertible in law by the triangular argument of Deep read §2.2.
  Use full closure of sends for avail. Physical children stay physical,
  hence close_restrict in Uniform2752PlayerGuards preserves every
  physical availability. The seed reply itself will be placed separately.
* For Q use the actual quarter sites, two degree-zero children at row
  two, and the examined nonces on an active record or all five on an
  inactive record. Use the recorded words at these packets. For M
  take V to be the full variable-index set with a dummy, using empty
  exclusion sets and fixed unused values for unused indices. Make
  candidates from examined active unary and half-pair calls with
  matching metadata. Replace just the selected sources by variables
  as in Physical menu §3.1. This gives VarSel. An ordinary source at
  that site and degree is in the exclusion set by definition, giving
  FixedIn for the half inputs. The active product support gives ValOut.
  Two matching candidates have identical evaluated operand lists.
  At each side a fixed and a variable source cannot agree by exclusion,
  and two variable sources have the same index. Fixed values agreeing
  give identical fixed constructors. Their answers agree since they
  address one physical cell. Thus the candidate pairs are equal even
  if repeated, giving UniqueM. Use the history's hidden test for hid.
* R records the remaining owner cells, including the frozen nonquarter
  part of inactive blocks. U records the upper cells. For a chain,
  phys is the full prescribed packet test and liveLab the corresponding
  stored label. This gives PhysLive by projection. Use suffix
  qualification for uavail. Elsewhere mark exactly the recorded
  domains, including every cell of a frozen block. Use the packet
  shapes of Machine reader §2, excluding forms and deep packets when
  taking these domains. This gives RecShape and UpShape. Take Δ.other
  to be gateOther of these families and Δ.bg. On unclassified cells
  use background, on frames use the realized physical answer, and at
  all candidate secret forms use the independent background. Fill
  outside D by a common default where no rule applies.

For a column with halves α,σ use these same data and place the
following words at **genuine** sites only.

1. Put the source raw entries and independent extension entries at
   the corresponding coefficient addresses with candidate σ.
2. At each salt address with candidate α put the retained high part
   joined to that message's start.
3. At each deep seed with first operand σ and second zero put the
   full sampled seed reply for the location. Its low bits give U.

Take independent background for the other genuine cells if any.
Use placeT with those genuine words and a dummy for free answers.
The three families are disjoint. No genuine cell is a prescribed
nonseed deep cell or a gate prescription, by packet shape. Thus
place_placeT and hI_of_seed give Place and genuine agreement.
In particular the column changes neither Δ nor tree nor labels.
The message answers in Δ.bg stay fixed. A different column changes
which salt, coefficient and seed sites are genuine, without changing
the prepared values. All non-genuine deep seeds will be filled by
refill. There is no requirement to disclose the source ticket's
secret or to move an old genuine reply into a non-genuine read.

## Capacity in place of localMask

Fix a column and an output pair (coins,table). Normalize both sides
of Template.room by the cardinality of the same LocalPool. The left
side is the probability of this pair **and** eligibility. To bound
it, complete the joint experiment before filtering as follows.

Use the physical sampling law also on unusable preparations for
this count, with fresh uniform physical frame and salt answers
where no decoder is used. No service on those rows is required.
Forget the source secret after integrating the conditional tags.
At each fixed source secret the forward law draws the raw array
with law nu and the extended values by index. The locations occupied
by genuine forms are the only part of this placement that changes
with the target halves. All their unoccupied alternatives have
independent background or fresh free words. Equivalently, for each
family exchange the two candidate locations at fixed index before
installing. Independent unused originals can be redrawn, since none
is used in a prescription. This assertion is about the law after
averaging over original tables, not equality of a conditional table
at a fixed source ticket.

For clarity, evaluate the unfiltered pair probability in forward
order. At fixed player coins and raw array, the upper block law is
uniform by chain inversion and the partition into recorded cylinders
and singletons. The deep bank is uniform by triangular reconstruction,
including the seed cells at the target σ. Given that bank and the
higher records, integrating the normalized owner statuses and
records gives a uniform owner block by the inverse change of base.
The nonraw extension cells are uniform. At fixed preceding records,
averaging the fibre selector and options gives uniform frame answers
by raw_ev. High salt parts and starts independently restore uniform
seed words at the target α. All remaining background words are
independent uniform. Each of these conditional laws is the stated
full law before any eligibility restriction.

In that calculation the unprescribed deep and gated coordinates,
excluding Gen at this column, can be drawn last. Indeed at fixed
records, all placements, selector, options and starts, these are
the complement cells of the corresponding cylinders. The record
extraction, carry and mask use none of them. Do **not** include a
complete old table in this conditioning. By [Reader exchange §2](ReaderExchange2752.md)
and Upper law §5.2 their conditional law is the product of uniform
words. Restricting the independent Tables D in LocalPool to these
sites has precisely that law, with the same number of extensions
for each assignment. Thus on the eligible part this experiment
has exactly the output of G.placed, including the actual coins.
The full experiment has exactly the originalAt marginal, namely
the product table with the nu array installed at the column.
Dropping the eligibility indicator increases the probability of
each particular output pair. Clearing the common denominator proves
room. Template.realize now provides the fallback and Physical, and
Template.fibres gives the free assignments on the expanded carrier.

This avoids a spurious independence requirement. For example,
fixing a source table entry in the ticket and then setting that
same prescribed entry equal to an independent Pool word cannot
work on every eligible row. Background.agree would demand this
if that prescribed entry were read straight from the ticket.
Template.room compares histograms after integrating the ticket.
It does not impose pointwise agreement with the independent copy.
This construction still requires formalizing the physical block
laws, release functions and per-row facts. It does not establish
the separate stopped-price bound or machine completeness.

## The two count equations on that same population

Here are the precise sums for the two uses of disintegration. They
condition on different data. Write E for Rows T a D R, L = |E|,
d = |D|, and fix halves i,j and a target c,y. For an eligible row
e let N_e be its mask on D at that column and t_e its fixedTable.
Use the test

    I_e = [coinAt e = c] · [t_e agrees with y on D outside N_e].

Group rows by their preparations after forgetting old free answers,
keeping all the words needed on D outside N_e, and keeping eligibility.
N_e and I_e are constant on each group. In each group one independent
uniform assignment on N_e hits the required restriction, with
probability M^(−|N_e|). The unfiltered physical target probability is

    p(c) · nu(gather(y at the column requests)) · M^(−(d−A)),

where A is the number of distinct installed raw requests, and p(c)
is the total private coin mass. Indeed those A entries determine
one raw array by gather_bij. Only the d−A other words have to be
matched in the product table. The target probability includes the
ineligible part, so the preceding capacity argument says exactly

    (1/L) ∑ eligible e, I_e M^(−|N_e|) ≤ supply(sk,c,y) / L.

Multiply by L M^d. The summands on the left are the integer weight
of SignLogInstalledGridCapacity2752 with the coin test, because the
arbitrary filler can vary at all d−|N_e| fixed indices. The result is
room_of_fixed.balance. This proof never needs to couple distinct
columns by one common table permutation. Retain the resulting back
from Template.realize and instantiate P.expanded with this back.
The free-data witnesses P.fibres and the physical witnesses from
realize then concern that very draw.

For the reader instead retain the original source key in the tag.
Take q = Q−2, n = q−4 in natural subtraction. Include an independent
Tape (min 4 q) factor in R, ignored by the template. For an eligible
copy use some b for the tag constructed above, repeated at every
column. For its observation take

    (r, H, (splitTape q n rfl).symm (prefix, suffix)).

Here suffix is the actual Tp n coordinate of P.expanded. For
ineligible copies take tag none, arbitrary observation, fee zero
and false indicator. Count on the original carrier before the
column-dependent fallback permutation or any exchange. A copy has
tag b with probability T.w b by the conditional interval lengths
and the coin marginal. Conditional on that tag the fresh r and H
have the two tab laws in atomLaw. The independent prefix and suffix
give uniform Tape q by the inverse equivalence. The unused parts
of the raw and ordinary pool and the common spare index integrate
to one. Hence the joint probability at b and observation y is

    T.w b · Pr[y | atomLaw q (gameAt b) (optionsAt b)].

This equality also holds at zero mass, with no conditional division.
Multiplying by the number of copies and repeating each over the
2^128 · 2^128 columns proves count of
[source_counts](../../src/Uniform2752ReaderSource.lean). Using an
all-zero prefix in this count would fail even if the prefix cost
were deterministic.

For the slot at b use PhysicalTag.slot with the actual scan, quiet
proof, coins, pk, empty labels and the classifier of Reader service
§4. The panel is constructed **before** r and H. Its selector is the
fibre table in b. Its payload consumes the separately supplied current
ticket and earlier issue annotations, and its nonframe rule consumes
only the earlier annotations. Specializing by Panel.schemaAt inserts
exactly es.map (record o) for o = opening (config g) r H. Extensionality
in es gives the same grant and sign as Δ. At a frame the answer is
selector(l,H l), at padding it is back, and on other packets the same
case analysis gives the deep, form and gate rules of Δ. These equalities
hold at arbitrary histories with the same total defaults, as required
by Draw.replay_kept. They concern the specialized service, not the
actual machine path.

Take fee to be the rational sum of the suffix tick fees on the
reader terminal core with otherBad cleared. Take η to be signal
on the original core or suffixHit on the cleared one. Both are
defined even if the paired physical path differs. By terminalPay,
casting fee + ind η gives exactly bill, including the fee on a hit.
PhysicalTag.calm proves Calm. Thus source_counts applies and gives
GridBounds.source. No success, no-hit or path-agreement filter enters
this marginal. To use the same choices in GridBounds.path still
requires the separate payment and replay estimates on this population.
