# H1 on retained ticket draws

This note derives the four premises of
[`LargePort.heavy_of_retained`](../../src/Uniform2752LargeRetained.lean)
from the schedule bounds in [LargePhysical](LargePhysical2752.md) and the
papers it cites. Those bounds are paper inputs. The Lean reductions do
not yet certify their probability estimates. The numerical tests below
compare schedule upper bounds against the committed prices. They do not
enumerate ticket tuples.

Write `u = 16·2^k`, `q = i+1`, `W = 2^20·10^6·weightW k q`, B = 2048
and Eⱼ = `deepAt j k q`. We use the uniform product of q helper tickets
and one target ticket, with no conditioning on a selected history.
The live ranges are 29 through 68, 72 and 73 for u = 16, 32 and 64.
In particular W is positive on every row.

## 1. Which event has to be priced?

For initial and date-four cutoffs a and b define

    S(a,b) = C(q,a)/u^a + C(q,b)/(16u)^b
             + 10 C(q,13)/B^13 + 11 C(q,15)/1024^15.

Let T(a,b) mean fewer than a initial centers, fewer than b centers at
four, at most 12 centers at each of 8,12,…,44 and at most 14 arriving
labels in each block. An arrival is a transition from a different site
to the target site. An immediate non-arrival contributes zero here.
An arrival on the fourth turn contributes one and survives to the next
boundary. A compulsory arrival is included in the same label set.

In [MarkedPhysical](../../src/Uniform2752MarkedPhysical.lean) the first
two filters test site equality at zero and four. The ten boundary filters
test it at 8+4b. The block filter is the union of the four transition
tests. Thus T(30,16) is exactly `sweepAllowed` and T(34,19) is exactly
`allowed` on `physical k q`. The separate resolution filter does not
restrict either event.

Let Cᵢ be the set of central labels at local time i of one block.
[MarkedRun](../../src/Uniform2752MarkedRun.lean) gives a single central
interval per label. Hence the four differences Cᵢ₊₁ ∖ Cᵢ are disjoint.
Sum the four identities

    |Cᵢ| + |Cᵢ₊₁ ∖ Cᵢ| = |Cᵢ₊₁| + |Cᵢ ∖ Cᵢ₊₁|.

The number of exits is the entering count plus the arrival count minus
the survivor count. This proves that the schedule counts the same exits
as [MarkedSurvivors](../../src/Uniform2752MarkedSurvivors.lean).
Take M to be the maximum over blocks 0 through 8 after subtracting two
at block zero for u = 16 only, floored at zero. No arrival occurs in
block zero, since both parents are below 1024 and their children agree
only for the same parent. Later blocks have at most 15+14 runs in Sweep
and 18+14 in First. Thus M ≤ 29 and M ≤ 33 respectively.

For a price endpoint e write Fₑ(l) for the nonnegative history sum at
that price with M ≤ l. Assign a draw to the least qualifying endpoint.
Use the initial term F₁(1), including M = 0. For consecutive endpoints
p,e use Fₑ(e) − Fₑ(p). This is an exact restriction of one sum because
each history preserves all entry, arrival and survivor counts. Any
subsequent relaxation is made within that restriction. In particular
one cannot subtract Fₚ(p). See [MarkedBrackets](../../src/Uniform2752MarkedBrackets.lean)
and [MarkedPartition](../../src/Uniform2752MarkedPartition.lean).

## 2. sweepRetained, q ≥ 46

Use [Sweep §§2–5](Uniform2754WorkerThreeEarlySweep.md) up to the step
before adding omissions. The following explains why that step bounds
the required intersection even if the spill overestimates the omitted
mass. An upper bound on the unrestricted probability alone would not
justify subtracting S.

Fix an actual regular draw in T(30,16). Record all runs, their common
target words and the exact slots unresolved by centers. Through turn 35
an unresolved slot either has a singleton witness or the short markers
have total weight Z at least the required length c. Thus the sum of the
singleton indicators plus (Z/c)^d dominates one, with d = 4, 3, 2 on
loads 46–51, 52–60, 61–73 respectively. A dropped test costs one.
Through the remaining eight turns use the complete-cover recurrence
of Sweep §5. Products of these nonnegative covers still dominate one
when labels recur. For m arriving labels divide ordered choices by m!.

Apply Sweep §4 Lemma 1 at fixed run data. Keeping only the last
prescription of a reused label makes its possible excess a matching
edge. Eliminate distinct outgoing sites of a root before relaxing
donor choices. This bounds the assignment sum by the product of
unresolved-slot prices Hₜ and prescribed contact prices Pₛ/B. At the
terminal column use the offset counts and the minimum with one from
[LargePhysical §2](LargePhysical2752.md). Average the common target
word once per block, recovering exact unresolved masks before charging
them. This ordering is essential since the signed rank expansion does
not preserve inequalities term by term.

For completeness, let Kᵢₑₗ(c,h) be the resulting nonnegative block
matrix entry from c entering labels to h survivors with the exit bound
l, including the width-16 allowance. It is the sum over arrival counts
and exact unresolved masks of their word multiplicity times the product
of Hₜ over that mask, with the rank denominator and arrival prices in
Sweep §5. Blocks 9 and 10 keep only the permanent limits. For terminal
vector gₑ and initial weights v(c) = C(q,c)(u−1)^(q−c)/u^q, c ≤ 29,

    Fₑ(l) = v K₀ₑₗ K₁ₑₗ ⋯ K₁₀ₑₗ gₑ.

Rounding g and each succeeding backward matrix action upwards or
downwards on the 2^−176 grid brackets this product by induction on
the number of remaining blocks. Write the results F⁺ and F⁻. Therefore

    Pr[regular ∩ T(30,16)] ≤ F⁺₁(1) + Σ_{p,e} (F⁺ₑ(e) − F⁻ₑ(p)).

Use endpoints 1,2,3,4,5,8,13,20,29 for the physical partition. The
stored allowance retains the original list without 4. All brackets
other than (3,5] are unchanged. In place of F⁺₅(5) − F⁻₅(3) use

    F⁺₄(4) − F⁻₄(3) + F⁺₅(5) − F⁻₅(4).

Both halves satisfy the same fixed-endpoint argument. In particular,
the first uses endpoint 4 throughout the contact and terminal prices.
The saving in ticks after canceling the common upper term is

    W (F⁻₅(4) − F⁻₅(3) − F⁺₄(4) + F⁻₄(3)).

Check its sign row by row. No monotonicity in the endpoint or
cancellation across different prices is needed. This check gives a
positive value on each of the 78 live rows. Adding the same S(30,16)
and multiplying by W therefore gives a number below the original
directed total, whose ceiling is `sweepTicks`.

### Sweep margins with exit 4

Run `python3 -IB docs/reduction/scripts/retained_h1.py` from the root.
It checks all 78 original ceilings against [LargePortTotals](../../src/Uniform2752LargePortTotals.lean)
and computes the directed savings above with exact rationals.
The least revised absolute margin exceeds 0.172063280366 tick at
(64,71). The least revised fraction of the cap exceeds 0.014041606237
at (64,47). The table shows the two closest rows under the old rule.
The script also contracts all nine positive brackets forwards for
these rows and compares each with both backward directions. The forward
calculation shares the price inputs. It checks summation and rounding.
The physical contact lemma remains a separate obligation.

| u | q | Cap | Old margin | Saving | New margin | Width of revised directed interval |
|---|---:|---:|---:|---:|---:|---:|
| 16 | 48 | 128678 | 0.020396959509 | 4103.945517773573 | 4103.965914733082 | ≤ 1.1·10⁻²⁴ |
| 32 | 47 | 960682 | 0.030838409013 | 51545.992385285406 | 51546.023223694419 | ≤ 5.16·10⁻²³ |

Margins and savings in ticks are rounded down independently to twelve
decimal places. At (16,48) the spill continues to use about
25801.10207610 ticks.

## 3. firstRetained and middleRetained, q = 29,…,45

Put T = T(34,19). For a date set I use the same bracket sum with
terminal and transition vectors indexed also by the First flags.
Write B(I) for its directed total, summed over j in I and over the
triple and other cases. The endpoints are 1,2,3,5,8,13,20,33, with
4 inserted at (32,29). We claim

    Σ_{j∈I} Pr[Eⱼ ∩ T] ≤ B(I)

for I = [0,26) and [26,36), with the corresponding guard prices.

Indeed fix j and an actual draw in the intersection. Before j every
slot unresolved by a center needs D or O. At j use the first-frame
orientation of [First §§2–5](Uniform2754WorkerThreeEarlyFirst.md).
Choose an inclusion-minimal family of large intervals preserving their
occupied union. Each has a private cell. After subtracting the endpoint
allowances, let c be the required occupied small-list weight. After
d choices its remaining weight is at least c−8d. Weight a choice by
its length divided by that lower bound while the list is active.
The sum over the next choices is at least one. Backward induction on
the permitted list lengths in [FirstInterval §2](DeepFirstInterval.md)
gives a cover of weight at least one, with complete triples treated
separately. This is the source of the two branch sums.

Only the nested near endpoint can share a simultaneous requirement.
For age z, the first one at position f in the next z+1 oriented target
bits pays 2^−f in the indexing of FirstInterval §5. If none occurs,
the compulsory arrival and immediate non-arrival alternatives each
pay 2^(−z−2). Keep the rank mask on a freed slot. The comparison holds
uniformly in the remaining target route for each choice, so summing
does not condition the route on which list was picked. Apply First
§§6–7 to eliminate contacts, keeping the exit restriction and flags.
For the shorter middle window use [DeepMiddle §§1–2](DeepMiddle.md).
At distance 44−j equal to 9,10,11–12,13–16,17–18 add respectively
(15,27), (3,63), (3,3), (0,3), (0,0) to the triple and other guard
numerators at each original flag. These cover simultaneous heads
including the possible lag-nine excess. A compulsory arrival is
already counted in the transition, whereas an immediate non-arrival
uses its separate price.

First §8 Lemmas 8–10 now count the surviving runs at each fixed target
word and then average the word. Start at flag zero with c ≤ min(q,33).
The exact-mask operators have nonnegative coefficients. Consequently
the same nested difference argument applies on the 2^−200 grid.
This proves the claim by summing the two branches, then the dates.
It uses the retained part of First §9 before adding any exceptional
mass.

For the early row bound W times B([0,26)) **plus W S(34,19)**.
For the middle row bound W times B([26,36)) alone. The original
ceilings of these quantities without endpoint 4 are the individual
successive differences in [LargeOriginalCaps](../../src/Uniform2752LargeOriginalCaps.lean).
At (32,29) let x be the original weighted (3,5] contribution, y the
sum of the new (3,4] and (4,5] contributions, and z the remaining
computed quote. By [DeepFull §2](Uniform2754WorkerThreeDeepFull.md),

    ceil(z+y) ≤ ceil(z+x) − floor(x−y).

The lower bounds on the two floors are 1518252 and 29459. This gives
exactly `firstPrice` and `midPrice` as upper bounds. At that pair
the recomputed early and middle quotes are below 46833662.780 and
1367698.589 ticks, against 46833664 and 1367699. The middle spill
is absent here. The consumer pays it once through the marked
exceptional-event bound, using the same T for every date.

## 4. finalDate, q = 29,…,45 and j = 36,…,43

Use the unrestricted event. Write L for the unit cap and W = wL.
Pull L through the bucket average as in [DeepFinal §1](DeepFinal.md).
The nine complete pieces partition occurrence cost. At stop s = 40
for j < 40 order degrees 3 through 10 and keep a residual. At s = 44
otherwise apply the region inequality to the sum of the pieces and
order degrees 3 through q. The second comparison gives no separate
bound on an individual physical piece.

Here is the resulting closed expression using the tables of DeepFinal
§§2–4. Set Q = 2048, H = 45−j, D = 2^(s−1−j). Let Bₛ be the
denominator of the integer terminal table V. For each retained joint
census state (c,a,h,z) of numerator y use

    e_d = [x^d] (1+8x)^h (1+4x)^z (1+2x)^(a−h−z) (1+x)^(q−a)
    P_r = Σ_{i,b} [Y^i Z^b] U · V(i+r,b),  r = 0,1,

where U is the product of the three lane factors in DeepFinal §2.
The reserve product occurs in the census weight once. The selected
noncenters give the elementary symmetric coefficient e_d. Reinserting
their lane factors preserves domination since their normalized
constant terms are at least one. The common center count c must stay
in U until after applying V. Add one loss state of weight 2E₀ with
profile (q,3,1) and maximize each P_r over c separately. This is
valid by the sorted-rate comparison and prefix loss estimate in
[LargePhysical §5](LargePhysical2752.md), without assuming monotonicity
in c.

For the ordered degrees the corresponding positive tick charges are

    T_d = W Σ_states y e_d (A_d P_0 + C_d P_1) / (2^256 D Q^(q+d) Bₛ).

The multipliers A_d,C_d sum the off and carried path counts with
multiplicity d! as in DeepFinal §3. For s = 40 use the additional
residual

    T_* = W min(1,2q/2^H) Σ_{d=11}^q 2 b(H,d) d! Σ_states y e_d / (2^256 Q^d).

By the preceding region comparison W Pr[Eⱼ] is at most the sum of
these charges. For s = 40 round the eight T_d and T_* up separately.
For s = 44 first combine all d ≥ 11 and round the nine resulting
labels up separately. In either case their sum is `dateCap k q j`
by the indexing in [LargeDateCaps](../../src/Uniform2752LargeDateCaps.lean).
This proves the last comparison under the cited history and table
bounds. In the 408-row replay the smallest gap between that sum and
the unrounded charges is greater than 0.04070256 tick at (16,34,43).

## 5. Scope of the arithmetic checks

Run the two generation commands in the headers of LargeOriginalCaps
and LargeDateCaps to reproduce the price columns. The special-pair
brackets are checked by the DeepFull script. The date generator checks
the digest of the nine integer outputs per row. For the unrounded
date comparison sum the nine arguments to the final ceiling in
`deep_final.row` before taking ceilings. No numerical comparison here
replaces the schedule domination, matching or history estimates.

The companion [sweep budget](../../src/Uniform2752LargeSweepBudget.lean)
stores the original eight-bracket directed retained part with denominator 2^176 u^q. Each
backward vector entry lies on the 2^−176 grid. The binomial starting
weights then give this common denominator even after summing bracket
differences. The kernel checks the price after adding the exact spill
and multiplying by W on every live row. Proving that the physical
intersection is bounded by this stored rational still requires the
schedule comparison in §2.

## 6. Lean proof map for the nine-bracket sweep

Start at [sweep_of_words](../../src/Uniform2752LargeSweepWords.lean).
For one width and load this yields exactly the weighted inequality in
`sweepRetained`. It is conditional on the following two estimates for
the **same** choice of word samples, rates and terminal vector.

1. `contact` bounds one unconditional probability with the bracket,
   initial count, all successor counts, adjusted exits and all arrival
   counts fixed. The right side is the binomial starting mass times
   the terminal price and eleven word entries. No division by the
   probability of the selected history occurs.
2. `evalBound` bounds the sum of the nine directed contractions by
   `1001 / 1000 * ninePrice k q`. The additional factor allows a
   conservative evaluation of the entries. The
   [nine-price comparison](../../src/Uniform2752LargeSweepNine.lean)
   checks this allowance against the original retained budget. The
   reference price alone gives no inequality for a choice of words.

[encoded_step](../../src/Uniform2752LargeSweepIndex.lean) proves that
each actual retained transition is feasible and has the indicated exit
index. [profile_cap](../../src/Uniform2752LargeSweepProfileCap.lean)
sums over arrival profiles, rejecting impossible ones, and
[cover_of_products](../../src/Uniform2752LargeSweepProducts.lean)
sums the accepted histories. [Words.capped](../../src/Uniform2752LargeSweepEntries.lean)
recovers the nonnegative word sum from the signed masks for either
cap. [walk_le](../../src/Uniform2752LargeSweepWalk.lean) compares the
crossing recurrence with directed evaluations. These reductions apply
to any admissible sample weights.

### Contact estimates

The following lemmas address different sums in Sites §4 and Sweep §4.
The matching lemmas are now connected by a conditional bound.

* [lag_probability](../../src/Uniform2752LargeSweepLag.lean) bounds the
  fraction of equal-length bit suffixes arriving at a prescribed site.
  Using it on a label requires a positive lag and uniform unexposed bits.
* [chronological_bound](../../src/Uniform2752LargeSweepChronology.lean)
  sums over labels in contact order. The order hypothesis allows an old
  source to appear at the next step only on an unchanged label. In the
  resulting `matchTotal`, each source can supply at most one excess.
* [unresolved_bound](../../src/Uniform2752LargeSweepSubset.lean) eliminates
  whole source slots from `matchingSum`. Its deterministic price inequality
  includes all candidate slots and applies to any unresolved subsequence.
  A selected tail can remain a destination for an earlier slot.
* [active_price](../../src/Uniform2752LargeSweepRates.lean) gives the
  selected-set inequality for the formal slot price under the rounded
  rate and ratio bounds. [checked_moment](../../src/Uniform2752LargeSweepCompare.lean)
  proves that through degree four the selected moment agrees with the
  mixed difference of the cumulant formula.

[records_price](../../src/Uniform2752LargeSweepJoined.lean) combines the
two matching sums. For a source set A and disjoint terminal set R,
each process numbers **all** targets in A ∪ R. Every nonzero excess
must come from A on a permitted edge.
[matchTotal_direct](../../src/Uniform2752LargeSweepNumbered.lean) pads
each nonzero assignment with empty choices off the targets. The padding
is injective. [flat_le](../../src/Uniform2752LargeSweepFlat.lean) sums
over disjoint monomials newest first, forbidding edges from a new
source to itself or any older site. Splitting off that source retains
every source site as a possible destination for earlier edges.
Reversing the list then permits chronological elimination.

[lagProcess](../../src/Uniform2752LargeSweepProcess.lean) gives one
such process with fresh allowances per label and prescribed bit
transitions after each visit. The enumeration provides an order even
when physical dates tie. A positive excess needs a reachable lag of
one to ten turns. The construction assigns zero to a repeated visit
whose previous prescription has yet to finish, including equality
of the end and new start times.

[Markers.cover](../../src/Uniform2752LargeSweepCover.lean) evaluates
the polynomial on a set of present sites. Its value is at least one
if a large marker occurs or if the short markers reach the threshold.
[Markers.acquire_eq](../../src/Uniform2752LargeSweepSlot.lean) evaluates
the acquisition sum for the same coefficients at the common local
maximum. For five large markers disjoint from the short sites, positive
degree and positive threshold this gives exactly the formal price.
The expansion sums over subsets of sites, preserving distinct sites
of equal weight.

For the application, the physical contacts must be covered by these
processes and the actual slot alternatives must imply the marker
condition. The concrete schedule, fresh and exit allowances, incoming
edge maxima, word counts, rate inequalities and terminal guard
bounds remain to be supplied.

### From individual tapes to a covered event

For a fixed assignment of labels to contacts,
[first_witness](../../src/Uniform2752LargeSweepFresh.lean) starts a
label off center, removes the excluded owner from its first fiber,
and accounts for the specified bits after arrival.
[chain_price](../../src/Uniform2752LargeSweepChain.lean) applies the
weighted suffix count repeatedly to that same label.
The product over labels and union bound over assignments are in
[labels_cover](../../src/Uniform2752LargeSweepLabels.lean).
This requires one witness for every accepted draw. A shared label
uses a single tape across all its contacts.

[event_price](../../src/Uniform2752LargeSweepEvent.lean) combines
coverage with the matching bound. Its fixed-contact estimate is
needed only for a union of sites realized by at least one event
outcome. [active_acquire](../../src/Uniform2752LargeSweepActive.lean)
allows a physical coefficient to be smaller than the formal one.
Only sites in terms of nonzero physical weight need to obey the
local maximum.

### Incoming charges

The ordinary and guard exclusions use the coordinate hypotheses in
[Frame](../../src/Uniform2752LargeSweepFrame.lean),
[Exit](../../src/Uniform2752LargeSweepExit.lean) and
[Guard](../../src/Uniform2752LargeSweepGuard.lean).
Given the resulting minimum lags and uniqueness per contributing
lag, [weighted_pair](../../src/Uniform2752LargeSweepIncoming.lean)
derives the coefficients 4 and 1 on ordinary D and O source rates.
For the guard these become 10, 4 and 1. The same module prices
repeated exit lags using a count limit.

[physical_incoming](../../src/Uniform2752LargeSweepOuter.lean)
uses the actual target path to define all candidate X sites.
One suffix of that path supplies both the residue shift and the
orientation at each lag. The guard includes the maximum over the
two lag-nine orientations. Here the grid terms use probability
units, so each excess includes division by 2048. The input weights
must already include the rate denominator. A bound on every final
suffix-table entry is still an explicit premise.

### Donor audit follow-up

The process retains the full transition mass at every site in A ∪ R.
At a previously visited terminal site the excess moves to the basic
charge. Distinct occupied sites pay at most the sum of terminal excesses
(`terminal_total`). Only early roots can supply matching edges.
The order uses odd early indices 2t+1, even arrival indices 2(s−9),
and late or guard indices 72+date. The near condition applies only
from early roots to ordinary destinations. The tape bound includes the
initial date and caps guard-tested labels at 44, other labels at 45.
The physical producer must still identify the tested labels and preserve
the uniform guard column.

### First and middle proof map

* `FirstBooks.verified` uses the stored wave words and the scan witnesses
  from `generators/LargeFirstBooks.py` at loads 29 through 45. It checks
  the same five caps for all 36 dates. `window_choices` reads the tape
  for at most min(h,36−j) doublings and bounds later image growth by two
  per step.
* `deep_route` chooses a large family on the actual draw. The small-list
  continuation sums over jointly injective assignments to the two lists.
  Every legal length works for this same family. In particular a length
  chosen from the interval data needs no independence from the draw.
* `retained_le` averages the nonnegative route sum on allowed draws.
  `firstPlan q r` uses the full five-depth test for at most five arcs and
  at most 144 remaining cells, and the depth-two test elsewhere. When the
  required weight exceeds eight times the remaining labels it requests
  one more label than is available. `impossible_zero` then makes the
  assignment sum vanish.

The remaining comparison to the numerical prices needs the simultaneous
contact, flag, guard and exit bounds on those averages. The finite list
superset in `listsOn` is for the proof of coverage only. The price
calculation must use the smaller interval enumeration.

### From a single history to a retained row

`split_value` fixes the initial count, eleven following counts, eleven
arrival counts and the three-bit activity history. `recorded_peak`
recovers the actual adjusted exits from those counts. For a given
endpoint the upper and lower evaluations share their transition prices.
Only the permitted exits differ. `filter_cost` applies the same test to
the ordinary and single-change paths. `path_difference` therefore cancels
precisely the histories inside the preceding bracket, with no subtraction
at endpoint one.

`fixed_contact` takes a bound for one such history at a time. The block
pieces must sum to the stated plain and modified entries and obey both
exit tests. `FirstRow.cost_le` handles the ordinary prefix before block
⌊(j+1)/4⌋, the single-change suffix and the directed grid. The first
eligible block combines the ordinary term with the modified term before
rounding. `first_row` and `middle_row` use those bounds and the sums of
the numerical quotes. The per-history contact estimate and the actual
matrix evaluation remain inputs.

### Exact word counts for the First rows

Fix the target's rank word throughout a block. `FirstAlphabet` uses
`Paths.radix` and `Paths.digitAt` and keeps repeated words with their
multiplicities. `ticket_mask` identifies the physical unpaid set with
the intersection of the misses of all labels. By `actual_run`, a
label entering at local index r in [0,4] follows one run up to its
first divergence or survives the block. Entry at 4 has no digit
test and contributes one survivor. `fixed_target` sums all sixteen
helper directions with the target directions held fixed. The first
difference at d has multiplicity 8 / 2^(d−r) and survival has
multiplicity 2^r.

`FirstRank` computes the inclusive counts for each mask by multiplying
the two-coefficient factors, tracking the exact number of survivors.
`target_sum` sums the target multiplicity once for the whole block.
`Masks.partial_count` proves the invariant of each subtraction in
`EarlyBlocks.pack`. The entries still count samples, with agreement
on every processed bit and inclusion on every remaining bit. Hence
the subtractions in natural numbers recover exact counts. Only then
does `Masks.payment` round each price upward to the 2^−320 grid.

`Front.mix_eq` distributes the six near ages among the unchanged,
free and compulsory cases. A free date erases a price factor while
keeping the original mask for flags and the test at j. A compulsory
arrival contributes to the survivor calculation and total arrivals,
with the falling factorial and the arrival denominator using one
fewer ordinary arrival. `Rates.lower_history` lifts both entry bounds
to a fixed timeline. `word_contact` takes the remaining comparison
from the physical average to these unrounded, weighted word sums.

### Joint masks and the physical average

For fixed owners and paths, the labels that ever visit the center of
block z are exactly its initial labels and its fresh arrivals.
`Ordering.separate` uses the single-run property to make these sets
disjoint. `Ordering.survivor_count` counts the compulsory arrival
once, outside the ordered list of additional arrivals.
[Rank.physical_block](../../src/Uniform2752LargeFirstJoint.lean)
recovers the full unpaid mask and outgoing count from these three
groups. The choice of order is arbitrary. `Rank.record_eval` identifies
the corresponding sample in the finite sum.

The rank average keeps one target rank per block. If c labels start
the block and m arrive, its denominator for rank words is
`radix(z)^(1+c+m)`. A label that reappears in another block contributes
a different coordinate. [Refresh.exchange](../../src/Uniform2752LargeFirstRefresh.lean)
swaps exactly the selected label and block coordinates with fresh
coordinates. This requires injectivity only inside each block. The
other input to the integrand must be invariant under this replacement.

In particular, the original event can read an off-center rank in
`GoodSend`. Applying the exchange to that event on the basis of center
masks alone would be unjustified. Instead, `Refresh.fiber_ranks`
first resamples all rank words in the average at a fixed initial
subset. The path and the terminal column stay fixed. At unpaid dates
before j, keep the off-center parent or immediate requirement. After j,
keep the off-center parent or joined requirement. The test at j,
the flag transitions, the terminal guard and all three counts per
block are retained. [Refresh.fee_upper](../../src/Uniform2752LargeFirstRequired.lean)
bounds the resulting fee by a function of the participant masks and
the fixed position data. `Refresh.fiber_bound` then integrates out
unused rank words.

On the pricing side, [Tariff.aggregate](../../src/Uniform2752LargeFirstTrajectories.lean)
sums the individual costs over all eleven blocks and the oriented
near words. Each block averages its target once across all of its
helpers. The direction pattern can depend on the near word because
the block sum is independent of that pattern for each fixed word.
The bound uses the same prices at both ends of an exit bracket.

The outstanding comparison must bound the integrated position and
mask tests by these priced samples. It must account for reuse of labels
at distinct dates, the allowed simultaneous assignments, the guard
and the near cases. Directed numerical evaluation is a separate
obligation.

### Position tests and late roots

[Columns.compare](../../src/Uniform2752LargeSweepColumns.lean)
uses a fixed set of labels selected for terminal column tests. For
those labels it preserves positions through 44 and directions below
44, and reconstructs the tested terminal column. For other labels
it preserves positions through 45 and directions below 45. The
extra fair bit makes this exchange bijective. The
[45-bit witness bound](../../src/Uniform2752LargeSweepTapeDrop.lean)
allows two completions of a 44-bit prefix.

[Refresh.projected_charge](../../src/Uniform2752LargeFirstCharge.lean)
takes an unpaid slot s other than j. At s every center must follow
the target. If D is absent the sibling is unvisited. If O is absent
too, neither a visit nor a send to the outer child is possible.
This contradicts the immediate test before j. After j the child
must be joined and unvisited.

For 36 ≤ s ≤ 42, [complete_cover](../../src/Uniform2752LargeFirstTree.lean)
descends both halves from this child. A half either uses its marker
or descends again. Union within a term counts a shared marker once.
At s = 43 the [last_marker](../../src/Uniform2752LargeSweepTips.lean)
argument uses only the marker opposite to the target bit. Thus every
selected marker at date 45 satisfies the retained endpoint rule.
The six noncentral guard offsets then give zero correction to a
selected marker.

[complete_price](../../src/Uniform2752LargeFirstForest.lean) embeds
these sets into the existing EndTree family. Within a term, equal
dates give equal ages and coordinates at that age range from zero
through at most 128. Reduction modulo 2049 is injective on this
translated interval. [tip_rounded](../../src/Uniform2752LargeFirstTipPrice.lean)
therefore gives the rounded complete-cover cost for physical
date-and-site pairs, conditional on the individual marker price cap.
This local argument leaves the simultaneous assignment and aggregate
price comparisons outstanding.

### Averaging over assignments and target tickets

[Tariff.covers_of_positions](../../src/Uniform2752LargeFirstPositionCap.lean)
reduces the First comparison to a position estimate. Fix an admissible
timeline and its exact initial center set S. Write u for the owner
width and c for the size of S. The trial draws one target ticket and
q independent helper tapes, each with an owner and 45 fair directions.
The weight in [trialMass](../../src/Uniform2752LargeFirstRelative.lean)
vanishes off the prescribed owner set. It sums the mask probabilities,
ordinary plans, consistent label assignments and selected route prices.
The rank words are averaged within the mask probability. Different
dates may use the same helper. Simultaneous distinct sites require
different helpers.

Let B be the schedule bill with the last guard factor replaced by
one, multiplied by (u−1)^(q−c)/u^q. This factor is the probability
of the exact set S. For h between zero and four, fix an ordered
h-tuple d of allowed nonzero offsets. Sum over injective assignments
of h outside labels. Each assigned helper must end at the specified
offset from the target at date 44. [positionMass](../../src/Uniform2752LargeFirstPositionMass.lean)
is the expectation of the trial weight times the number of these
assignments. The open inequality bounds this by B times (r/2048)^h,
where r is the terminal rate selected by the last flag. For h = 0
the unique empty assignment gives the ordinary estimate.

The column comparison preserves the cap at one. For the first bound,
drop the guard test and use all 45 directions. For the second, fix
the exact set at the target and the outside witnesses. The labels
tested for the guard keep 44 directions and their terminal columns.
All other labels keep 45 directions. The retained-tip exclusion
ensures every required helper site is still read. Averaging the
target column by a reversible swap leaves the required sites,
timeline tests, rank masks and route price unchanged.
[The column count](../../src/Uniform2752LargeFirstGuardGroups.lean)
sums over the offset tuples and divides by 1020^(1+C+h), where C
is the final center count. The witness ordering contributes the
factor 1/h!. The two bounds can be pooled over all plans and target
tickets before the cap is applied, since the sum of minima is at
most the minimum of the sums.

The position estimate still needs a simultaneous counting argument
for the near cases, marker assignments and repeated labels. The
reduction alone gives no numerical bound.
