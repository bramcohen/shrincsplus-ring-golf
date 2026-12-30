# R9 first launches on the capped signer

Referee note for [NonceRisk](Uniform2754WorkerThreeNonceRisk.md) §§1,5,
[Projected markers](ReaderProjectedMarkers2752.md) and [R9](ReaderR9Proof2752.md)
§§4–5. The two numerical estimates pass. The prefix argument works
under the local physical inputs specified below. In particular it needs
a clear witness and a destination projection. A successful sign alone
does not give either input.

## Which inequalities

Use the namespace `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`.
Put H = 2^128, f = 1/H = Short2755.Windows.floorQ, Z = Ω₀ × Fin H × Fin H,
C = |Ω₀| H². Sums count copies. The two targets in
[ReaderResidual2752](../../src/ReaderResidual2752.lean) are the binders
of `installedPath2752_gates_pop` and `residual_pop` (specialize H).

    hI_pop   ∑z ind(I z) ≤ C / 2^1500 + 119808 f ∑z Kc z
    hKb      ∀ ω, 119808 ∑a,s Kc ω a s ≤ ∑a,s star ω a s
                  + 119808 ∑a,s M ω a s + 3115008 · 2^40 H² ind(¬Us ω)

In the separate [297b9de89 gate wrappers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/297b9de89b7db2e3a6ad7df63471e590adbb5472/src/ReaderPopulationGates2752.lean)
`installedPath2752_gates_pop` and `installedPath2752_place_pop` these
are **hI** and **hK**, with hK already summed over ω and the last
term replaced by 3115008 · 2^40 ε C. Use |{ω ∣ ¬Us ω}| = ε |Ω₀|.
The same inputs below give `Population.grid_risk` and
`Population.grid_slots` in [the grid](../../src/Uniform2752ReaderPopulationGrid.lean).
Neither proof needs a per-exterior repeat estimate.

## The probability space

Use the full destination marginal PM, before testing usability, success
or the player transcript. For each p retain the coins, keys and destination
table except the full answers Vₚ at 4n × 5 genuine quarter packets.
Include the full comparison tables in the finite domain, extending by
independent words if necessary. Row-two zeros come from retained deep
data. Thus the deleted addresses are the same throughout a fibre.
The packet fields in [CallsAddress](../../src/Uniform2754CallsAddress.lean)
separate positions, rows, sites, degrees and nonce choices. Installation
must leave these cells free and use none of them to determine installed
cells. Given this input, changing the 20n words before installation
bijects the preimages of any two completions, with inverse replacement
by the old values. PM transfers the identical counts to Z. Number copies
within each completed cell separately to obtain `splitP` of
`hI_of_vp_fibers`. Equivalently sum with that common multiplicity in
`grid_risk.risk`. Do not retain a source tape or a derived failure bit
that reveals a deleted word. A one-bit example shows why. If a retained
bit equals the deleted bit, the fibre at one contains only ones.

## Independent check of G

Let D = 131 · 2^121. The largest projected atom m is
⌈2^64/131⌉ / 2^185 by counting residues at fixed low 121 bits.
Then Dm ≤ 1 + 130/2^64 < 1 + 2^−56 and m ≤ 63f/64.
Fix the deep data. Each unary map and the half-pair map uses its own
independent word array by packet separation and the ordinary table law.

For a specified output peel a composition of at most 15 independent
maps backwards. Given a set of size s the preceding count X has
E exp(tX) ≤ exp((1+2^−56)s(exp t−1)) by multiplying the D indicator
averages. Starting at t=1/256, increase t by a factor 65/64 per peel.
All parameters are below 1/128, so exp t−1 ≤ t/(1−t) makes each
new parameter sufficient. Starting the reverse process at a singleton
therefore gives Pr[X_final > 2^20] ≤ exp(1/128−4096) < 2^−4095.
On success every pushed atom is at most Bf with B = 2^20.

For two such probability vectors u,w on at most 2D inputs, independent
of the current table, the distinct-input collision statistic is
∑y U_y W_y − ∑i u_i w_i, where U,W are bucket masses. Its expectation
is at most m. Clip each mass at L = 2^31 f before multiplying, leaving
the subtraction unchanged. The mean can only decrease. A bucket size
has exponential moment at 1 at most exp(2Dm(e−1)) < exp 6, so except
with probability D · 2^−2042 all sizes are ≤2048 and clipping is exact.
Changing input i changes the clipped sum by at most 2L(u_i+w_i),
accounting for both buckets. The sum of squared bounds is at most
4L² · 2Bf · 2 = 2^86 f³. Reveal inputs one at a time. Each increment
of the conditional mean is centered and bounded in absolute value by
the corresponding change bound b, by pairing suffixes. Its exponential
moment at λ is at most cosh(λb) ≤ exp(λ²b²/2) by the chord bound.
At λ = 2^150 the total log moment is ≤2 and λ(f−m) ≥65536.
Thus the extra tail is below 2^−4095.

For quarters push the two independent nonce labels through the higher
unary degrees. For halves choose the first differing quarter index side
and enumerate **all** pairs of opposite labels. At degree seven embed
the two pushed laws along those two lines of the ordered pair domain,
merging coincident lines. At lower degrees include the corresponding
line map and higher half unary maps. Each composition has length at
most 7+1+6. The compositions can overlap. Bound preimages separately
before conditioning on both, then use independence of the current map.
G requires both preimage bounds and the distinct-input estimate for
every test. It uses no Vₚ. The count and union bound are

    2^37 · 384 · 300 · 8 · D² < 2^320
    Pr[¬G] ≤ 2^320 ((2D+1) 2^−4095 + D 2^−2042) < 2^−1500.

On a good fibre charge the first equality in descending degree.
Quarter degree seven costs at most m. Equal half input pairs already
give a quarter equality on the differing side. For all other first
equalities retain only distinctness of the current inputs. Fixing the
opposite labels uses a disjoint quarter site, so the two differing
nonce words are still independent before any exclusions. Average the
distinct-input bound f back over those labels. Conditioning on absence
of earlier collisions here would lose the product argument.

For each rank a²+t take (a,t) if t<a and (t−a,a) otherwise. Project
the ranks below the cap once for halves and again for quarters.
The last column is 8n times the sum of k(k−1)/2 over the six counts.

| n | cap | halves | quarters | coefficient |
|---|---|---|---|---|
|16|616|25,25|5,5,5,5|81920|
|32|274|17,17|5,4,5,4|77824|
|64|211|15,15|4,4,4,4|119808|

An examined repeat is covered by the full lists even under adaptive
stopping. This bounds the fraction of **all completions** giving a
repeat. Conditioning on inactivity itself is unjustified.

## Mark the first launch, even if that visit failed

Use Iₚ exactly as in [R9 §2.2](ReaderR9Proof2752.md), including Clear,
agreement through the sign at i*, and active earlier issues. The
winning upper stages succeeded. By the installed activity criterion
and rebase, a successful owner outside the kept mask must have an
examined repeat. This is the physical implication needed here.

Write πₚ for deletion and mark p at z iff some w with πₚ w = πₚ z
satisfies Iₚ. Let Kc count marks. For `hI_of_vp_fibers` take Bad = ¬G,
BaseGood = G and marked, Ip = full repeat, Pp = marked. Then hBad
is the union bound, hCov uses w=z, hPp is transitivity and hRep is
the full-list calculation. For `grid_risk` use hit p z = G z ∧ Iₚ z.
Its count is zero on an unmarked fibre and otherwise bounded by the
repeat count times multiplicity. This proves hI_pop with Bad paid once.

For the marker transfer there is a useful weakening of R9 Lemma 4.1.
**Choose the earliest actual launch at p anywhere through the winning
visit**, and let i ≤ i* be the padded sign containing it. There is no
need to prove that a previous unsuccessful visit at p would have
succeeded. Even when i < i*, all signs strictly before i were active,
agreement holds through i and the padded tree inserts the same block
before every sign. In particular we do not need the status of the
marked visit on the new completion. If the stronger identification
with the winning launch is desired, it needs replay of the incoming
carry, initialized owner state and answers at p across visits. Then an
earlier launch would also succeed, exiting the current scan or issuing
earlier at the same inactive place. Ordinal counting alone cannot show
this identification.

I checked [the integrated image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8a234639ffbc314c1e3f6cd979cb6a276f2111ab/src/SignLogCode2752.lean)
on bramcohen/w2-a5-integrate. SignLogImage2752.sub_eq identifies
SignerLog.sub with images2752 there. Expanding 125 blocks of 64 words
and the last six words low first gives 32024 bytes, SHA-256
`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`.
At base 0x1000 the owner call instructions are

| PC | word | JAL x1 target | return |
|---|---|---|---|
|0x718c|0x334000ef|0x74c0|0x7190|
|0x7244|0x1e5000ef|0x7c28|0x7248|
|0x72fc|0x110010ef|0x840c|0x7300|

Use arrival before executing the call, with mem[4320] = Keys.pos p.
The older 0x7164 is a store, not itself a call. The word at 0x1454
is 0x00f00393. [slot_steps](../../src/SignLogCapSlots2752.lean)
tests the paid count against 15. With one owner call at most per
paid visit, each previous launch in this sign consumed a failed payment
and the current payment is allowed, so its zero-based ordinal is <15.
Counting the actual sign calls under underCap gives sign ordinal <2^40.
The code check verifies addresses and constants. The scan invariant
linking those PCs, payment count and position to visits is a separate
physical input.

### Strict prefix exclusion

On w traverse all preceding commands and the current sign up to entry.
Key generation, salt frames and upper calls have disjoint packet formats.
The fixed fill at p uses rows 45 through 2, whereas Vₚ uses row one
degree seven. Other owner searches, including failed ones, have a
different packed position. This uses the actual-query classification
of [SignLogAtRequest](SignLogAtRequest2752.md), including initialization
and retries. There was no earlier owner entry at p by choice.

If there was a public Vₚ read, take the first. It is uncached, and
no earlier ticket issued at p. By locality of the grant closure, grants
elsewhere cannot release the row-two zero at p. Hence for its decoded r,
zavail es (Q.zeros r).1 = false and r.x = Q.Z (Q.zeros r).1.
This is the first disjunct of [QData.Hit](../../src/Uniform2752CoupledQuarter.lean)
even for a nonce outside the examined prefix. It does not require
Q.pnonce. This step needs Q.isQ and gate routing for **all five**
genuine addresses, including any unexamined ones. The agreed Run on
w would have OtherEvent, hence gridIEP before i, contradicting Clear.
Dropping Clear fails as a general non-reading assertion. A player can
ask a fixed genuine packet by chance before its first sign, regardless
of whether it knows the operands.

Induct on real execution steps from key generation, retaining control,
memory, public transcript and both ordinals. At a nonrequest the next
state is deterministic. At a request on w the address belongs to the
run domain and survived deletion, so z returns the identical word.
Thus z reaches that very call with the same position. This proof
stops before the call and assumes no success, usability or later budget
on z. On one z the ordinal pair identifies one PC occurrence and one
position, so by injectivity of Keys.pos distinct marked places have
distinct pairs. Widen the second ordinal to Fin 26. This supplies
`kc_unusable_le` and the off bound of `Population.grid_slots`.

### Usable copies and changing prescriptions

For usable z compare **its own** real and Run configurations through
the sign node i, stopping early at the first uncached Mid at p. Keep
equality of the entire pair including release bits on z. Across w and
z compare only public histories and actual replies. The raw trees
agree by coins and key generation. The local inputs here are the
destination fixed point and isolated-record recovery of
[Projected markers](ReaderProjectedMarkers2752.md), grant locality,
and the active writer lemma for each earlier completed sign. In detail,
replay the upper records on unchanged upper cells, then for each q ≠ p
replay the owner on its unchanged deep data and own packet cells.
Induction on those isolated reads preserves the selected records,
including failures. Only p's leaf decision may change.

* At a prior sign every earlier rejected candidate still rejects.
  A bare failure is unchanged. A bare success elsewhere sees the same
  mask. One at p could not have passed the upper stages since that
  would have launched at p. The same upper rejection remains. The
  issued candidate was elsewhere and active, so the same selection
  and writer give the common return and grants. This argument needs
  the writer on this completed invocation alone, without Keep on z.
* At a cached ask use the agreed history. At a fresh ask the genuine
  seed test is unchanged. Deep and quarter missing-input tests use
  retained labels and earlier grants, upper tests use the same openings.
  At other owners the middle selection and hidden operands also agree.
  Thus by Clear on w the only possible new input event is a middle
  hit at p. If present, record this step. Otherwise apply
  [coupled_gridP](../../src/ReaderGridP2752.lean) **at z**, with
  u < i ≤ i* < N, the induction equality, the ask decomposition,
  cache miss, non-Gen and no gridIEP at u. The conclusion of
  [Coupled](../../src/Uniform2752PlayerPathCases.lean) is exactly
  h_z(q) = answer_z(es,q,visible_z). The left side equals h_w(q)
  by deletion. This covers free-to-prescribed and prescribed-to-free
  changes equally. Equating suffix tapes or transporting Presc across
  copies would be unjustified. Updating both sides on z with the same
  reply preserves their release bits.
* The padding asks at integer 255 are background, never Mid, with
  ignored continuations. A stopping hit must therefore precede the
  block. No claim about sign output at i is required.

For `kc_usable_le` let inSign mean reaching i without stopping. Take S
to be the image of i on that subtype and signOf the image map. Equal
i fixes a sign ordinal on the one real path, so the launch injection
gives fib26. Map (i,j) to i−3115008+j. The block exists because the
common padded path reaches i. Two different such blocks cannot overlap,
since then the earlier sign node would itself be an ask. Within a block
cancel the offset. This proves padInj. For all other marks take the
stopping time as midSlot. By [Mid](../../src/Uniform2752PlayerResidual.lean)
it is an uncached decoded hit. A single Run step has one query and
the decoded header identifies one place, proving midInj. Thus
119808 Kc ≤ star + 119808 M, since 26 · 119808 = 3115008.
Use nonnegativity of both counts and `hKb_of_markers` for hKb, or
sum via `Population.grid_slots` for hK.

The argument removes cross-visit owner success replay from the marker
count. It does not discharge PM, actual trace classification, the
activity criterion, gate coverage, local record recovery or the writer
from the machine code. Those remain shared physical obligations.

## Lean transcription

[NonceRisk.hI](../../src/Uniform2752NonceRisk.lean) takes PM as a
constant multiplicity identity for every function of the deleted
tuple. It applies activity before summing, retaining the full fibre.

[NonceReplay](../../src/Uniform2752NonceReplay.lean) separates strict
real-prefix exclusion from service agreement until a middle hit.
The predicates are indexed by execution step on the two paths.

[NonceSlots.charge](../../src/Uniform2752NonceSlots.lean) builds the
two embeddings into middle hits and padding using the 15-call ordinal.

[NonceTransfer](../../src/Uniform2752NonceTransfer.lean) records the
owners on the named local hypotheses and proves onBound and offBound.

[NonceGrid.hK](../../src/Uniform2752NonceGrid.lean) sums both cases.
Use R = S = Fin (2^128) for hI and hK and simplify Fintype.card_fin.
Both use the identical projected witness. The gate wrappers themselves
remain on the separate integration branch.

[NonceUnion](../../src/Uniform2752NonceUnion.lean) reduces rare and
goodMap to individual comparison bounds. menuCounts checks the numeric
caps given the six projection sizes for each width.

## Elementary exponential certificate for transcription

For a finite uniform sample use unnormalized sums. Let Rᵢ be the
conditional mean after i entries. On each prefix fibre the next
increment has sum zero, and λ times its absolute value is bounded
by λbᵢ ≤ 2^150 · 2^53 · 2^−256 < 1/2. For x ≤ 1/2,

    exp x ≤ 1/(1−x) ≤ 1+x+2x².

The first inequality follows by multiplying exp(−x) ≥ 1−x by
exp x. For the second, clearing the positive denominator leaves
x²(1−2x) ≥ 0. Apply this with x = λ(Rᵢ₊₁−Rᵢ). Summing cancels
the linear term on each fibre, even weighted by exp(λ(Rᵢ−R₀)),
which is constant there. Therefore the next exponential sum is
at most the previous one times exp(2(λbᵢ)²). This variant of
the chord estimate gives log moment ≤ 8 instead of 2, still
sufficient since 65536−8 ≥ 4095. For the reverse preimage peel
use the first inequality alone at t ≤ 1/128, giving
exp t−1 ≤ 128t/127. In either case if ∑ exp X ≤ C exp a
and X ≥ a+k on the event, its count is at most C/2^k since
exp k = (exp 1)^k ≥ 2^k.

[NonceExp](../../src/Uniform2752NonceExp.lean) supplies the elementary
peel rate, weighted step and event count.

[NonceTails](../../src/Uniform2752NonceTails.lean) iterates the centered
exposure steps, reverse row moments and occupancy bound. These results
take their local moment or centered increment assumptions explicitly.

[NonceRow](../../src/Uniform2752NonceRow.lean) evaluates fresh-table
exponential products and bounds a bucket using only the atom bound
and domain size.

[NonceExposure](../../src/Uniform2752NonceExposure.lean) gives the
prefix cancellation and clipped tail from conditional means with
bounded changes, including the scaled square budget.

[NonceCompare](../../src/Uniform2752NonceCompare.lean) combines two
preimage tests per label, one occupancy test per label and one clipped
tail. firstComparison converts a distinct-input estimate to the rational
argument of goodMap.

[NonceClip](../../src/Uniform2752NonceClip.lean) proves the deterministic
change bound by summing the two changed bucket indicators.

[NonceAssembly](../../src/Uniform2752NonceAssembly.lean) imports the
whole transcription. issueBound and hK are the population entry points.
MapFacts records the three per-test tail conclusions needed after
transport to the destination population. RepeatFacts indexes the
first equalities by Fin 119808, filling unused slots with false. Actual
row exposure, fibre identifications, and the first-equality cover for
the installed records must still instantiate these structures.

[NonceFirst](../../src/Uniform2752NonceFirst.lean) proves the goodMap
input directly from chain comparisons. An equal half argument descends
to a quarter zero. Otherwise the test retains just the preceding input
inequality, with no restriction on earlier degrees.

[NoncePairs](../../src/Uniform2752NoncePairs.lean) supplies the two
count cases for chainBound from pushforward product laws. Different
inputs use the full conditional product at fixed opposite labels.
The nonce case needs just one maximum atom and the other total mass.

## Connecting the physical suppliers

Specialize π and v to [the PM branch](https://github.com/bramcohen/shrincsplus-ring-golf/commit/5ea23b00ae416fb83233b5f15a3545316090ba07).
Use quarter_book on the domain inclusion, and define deep by a function
on the deep restriction. compute_deep identifies its masked and genuine
values. The zero-tuple cell count in physical_pm is exactly mult, so
hI takes its sum identity directly. Equality of retained projections
gives equal erased tables, hence equal replies away from the tuple
by erasing neither side at that query.

On [the menu branch](https://github.com/bramcohen/shrincsplus-ring-golf/commit/664edcad449f7959bb46bd9c3a3c55c70c3ab109)
specialize Data.all_five to the actual PM packet using siteIndex.
For a general placement gate, first_read gives the input event at a
fresh real ask with an unreleased first operand. Only the earliest
deleted read needs this implication. Before it the cache contains
no copy of this address. LocalRecord.replay transports every isolated
record computation whose visited reads avoid deletion. For a fresh
service input, eliminate the unchanged-event case by Clear, using
the resulting equality to identify the old record. A changed middle
test at p is charged directly. Recovery of verifier cuts alone would
not imply agreement of the service gates.

The remaining inputs include the actual grid equivalence and installed
book domain, the physical deep algorithm's dependence only on DeepDomain,
the first-read trace and grants, activity, comparison-table exposure,
record read sets and event classification, per-command writer and
coupling premises, launch counters and padding. These are distinct
from the finite sum, decoding and deterministic replay identities.

[NoncePhysical.physicalIssue](../../src/Uniform2752NoncePhysical.lean)
uses physical_pm directly. actualCells rewrites the masked zeros to
the actual ones by compute_deep. outside gives the retained read law.

[NonceGate](../../src/Uniform2752NonceGate.lean) applies all_five at
each tuple index and uses first_read for an arbitrary placement gate.
gateCoverage needs a fresh ask witness only at the least deleted read.

[NonceRecords](../../src/Uniform2752NonceRecords.lean) applies
LocalRecord.replay on the common retained read set. Define the
test predicates on both endpoints before observing the service event.
[NonceInputs](../../src/Uniform2752NonceInputs.lean) constructs RealFacts
and ServiceFacts from the first query, old Clear and classification of
new inputs into a middle hit or a retained test. This leaves the
classification and read-set proofs explicit.

### Integration checklist

[NonceInstalled.installedK](../../src/Uniform2752NonceInstalled.lean)
uses the marked subtype's place in both fields. Use the same projection
and issue event as physicalIssue. The following data remain parameters.

* Supply the destination product index, installation and exchange
  equivalences, domain inclusion and physical deep computation. The
  zero-tuple multiplicity is derived, with no separate PM sum premise.
* Give the issue cover, R3o activity, and the product-law and exposure
  identifications for rare and goodMap. The numerical inequalities
  alone do not identify the physical comparisons.
* Instantiate the first ask with its exact run step, cache state,
  shape, disjointness, genuine first operand and grant locality.
  Supply witness Clear, internal trace separation, initial agreement,
  deterministic transitions and the bounded payment ordinals.
* Supply each isolated record's read set and avoidance, deterministic
  transition, initial state and both traces. Classify fresh events
  using common prior grants and old Clear. The per-invocation writer,
  fresh coupling step, other deterministic steps, sign ordinals,
  paid padding, middle decoding, count domination and unusable fraction
  remain explicit in ServiceInputs and installedK.
