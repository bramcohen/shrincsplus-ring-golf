# A one-block rank bound for the shared Product bank

This is a paper proof with an exact integer check. The claim is about
the sum for **one fixed active roster**. It uses no distribution of
prefixes, no later page values and no restriction on the number of
inactive labels. The comparison reduces to 21 cumulative
inequalities per exit and profile. They are necessary as well as
sufficient. The stored entries are the least possible cumulative
upper bounds on their grid.

The definitions below use revision `c8d4922e`. A Lean proof still needs
the counting identity of §3 and the
finite bank comparison of §4. This note does not certify the 99
root values or assume a recurrence for reaching the next block.

## 1. Statement

Let H be any finite type with decidable equality. Assign each
label a history kind by a function f. Use width u in {16,32}, block h < 11,
shape g = [shapeOf u h](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommon.lean#L442-L443)
and N = [radix h](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Paths.lean#L12-L14).
Take subsets A,W,L of the free, older and fresh pools, respectively.
The [roster P](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupActive.lean#L32-L37)
contains all k centers and these three subsets. The four pools are
disjoint by their kinds, so |P| = k + m with m = |A| + |W| + |L|.
Require k + m ≤ 8 and m ≤ 4. Use exactly one of these rows.

| Role | sw | sh | Further restriction |
|---|---|---|---|
| 0 | false | false | none |
| 1 | true | false | W has size 1 |
| 2 | false | true | L has size 1 |

Call this condition on the three rows `RoleModeMatch`. For
`RankStepHolds`, the assertion (1) under these hypotheses,
role 1 requires exactly one older entrant. Indeed
[normalizedRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupRates.lean#L20-L29)
with sw true and sh false weights just that label at date 0.
The free labels and any fresh labels have the ordinary rate.

The caller can impose the stronger condition A,L empty in
role 1. [spikeW in subtotal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupRates.lean#L66-L79)
requires all three sizes (0,1,0). In
[rawOffersExact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommonV2.lean#L54-L89),
t counts selections from the free and older labels, l counts
fresh selections, and m = t+l. The only role 1 term comes
from t = 1, l = 0 and the older summand. All other retained
selections use role 2 when l = 1 and role 0 otherwise.
This accounts for 217 groups under the stronger restriction.
The local statement also covers the other 36 groups in §4.

Use only role 0 when g < 4 or m = 0. Take any d in {0,1,2,3},
initial lane r in 0,…,48 and natural shift v. At h = 0 require
m = v = 0. For every exit (a,c), let V(a,c,·) be an arbitrary rational
function of a natural lane, nonnegative and weakly decreasing on
0,…,48. No order between different exits is assumed.

Use [Pick u h f P](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupSlim.lean#L11-L12) and
[emit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupSlim.lean#L42) on this roster. Each
pick p gives [runs and counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActiveShape.lean#L27-L33).
Write a for the number of .two exits, c for .one, i for the number
live at slot 3 and e for the number of sends. Give each label one
word zⱼ in Fin N. Set F = [Frame.outcome](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsTicket.lean#L98-L99)
on this block, these runs and z. Write

    Y(0) = V(a,c,0),
    Y(t) = V(a,c,cl(r, t − 5 + v))      for 1 ≤ t ≤ 20.

All lane differences are signed. The [clamp](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductStore.lean#L106-L107)
keeps r = 0 at zero and otherwise clips the sum to [0,48].
Define the exact row payment B(p,z) as follows.

* If the runs are not [retained](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainBins.lean#L34-L37),
  pay (F/N) Y(0).
* Otherwise pay

      Σ_{j=0}^11 [bin(N,F,j)/(2048 N)] · Eₛ Y(5 + j + e − m + s).

  Here [bin](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29BinMass.lean#L6-L8) is the integer tent. For h > 0
  use s = 0. For h = 0 use the two adjacent shifts and weights of
  [EventsV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEventsV2.lean#L409-L434) at i. In particular
  [σ₀(1)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPCoreQuotaV2.lean#L22-L24) is 1/16, giving s = −4.
  At i = 2 use zero. At i = 3,4 the lower shift is −1, and
  at i = 5,…,8 it is −2. For i ≥ 2 the weight on the higher shift
  is (2/i)·2^(−lower shift) − 1. A retained pick always has i > 0.

Write Dₚ for the product over P of
[localCost sw sh d](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryGroupRates.lean#L20-L29)
on the history kind and emitted choice. Get the edge list at
[groupIdx g role k m](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommon.lean#L434-L440)
from [sharedEBank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEBankDefs.lean#L5925).
For each edge E take its own exit (E.a,E.b) in Y.

**Rank step.** For all the choices above,

    Σₚ Dₚ (Σ_z B(p,z)) / N^(k+m)
        ≤ 2^(−60) Σ_E Σ_{t=0}^20 edgeVec(E,t) Y(t).              (1)

The right side uses precisely
[edgeVec](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommon.lean#L928-L934) and
[laneMix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductStore.lean#L134-L135) with a page that ignores
its block and state arguments. A single d is fixed before the
left sum, including all its alternative activation dates.

### 1.1 Why a send advances the bin

The exponent here comes from
[blockThetaV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPCstDefsV2.lean#L33-L51).
Take a physical realization of the picks and give every label
outside P a dark run. In
[suffixEntries](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPCoreQuotaV2.lean#L59-L66)
let Aₕ be the sum of `added` at the four target parents of block h.
Peeling h from the interval [h,11) gives

    suffixEntries(h) = Aₕ + suffixEntries(h+1).

There are three counts that can occur at this step. By
[eventUsed and eventExtra](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsPhysicalRun.lean#L16-L48),
the labels used in the block are exactly the nondark labels
off center at its start, and the extra labels are exactly the
[wide runs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsSegment.lean#L18-L24).
That is m used labels and e sends. A send's chosen child hits
neither target child. Its other child hits the unchosen target
child, which triggers [Used](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Contacts.lean#L21-L28) but adds no
incoming label. Thus
[blockLabels](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Contacts.lean#L175-L180) reads

    m = Aₕ + e,            2^(−Aₕ) = 2^(e−m).

The intermediate [charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Contacts.lean#L182-L187) subtracts at most
one send, and [ChainBins.arrivals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainBins.lean#L34-L37)
counts all m tolls. All m enter nextLane
in [ChainBins.row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainBins.lean#L85-L91). Replacing Aₕ
by m at fixed lane and bin can only increase the payment
for a decreasing continuation with the same clamp.
Inequality (1) bounds the Product row defined here. It makes
no claim about that larger payment. A send's radius affects
the exit in §3.1, independently of this exponent.

To see the lane sign, fix the remaining amount z′ ≥ 0.
By [futureStep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsStrip.lean#L44-L51),
[frameValue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsPhysicalRun.lean#L80-L87) and
[mass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Lanes.lean#L14-L17), the current amount inside
[the suffix fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPCstDefsV2.lean#L42-L52) is z′ F/N.
Apply [binFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEventsV2.lean#L356-L362).
The term at j has weight bin(N,F,j)/(2048 N) and multiplies
the threshold by 2^j. When the suffix stays occupied,
factor out the common terminal count, next suffix power
of two and next [stageFactor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPCoreQuotaV2.lean#L68-L75).
The current stage contributes σ₀(i) at h = 0, χ at h = 3
and one otherwise, relative to the next stage. Expand σ₀
by [fee_sigma0_split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEventsV2.lean#L427-L436).
At h = 3 take one term of the separate quota comparison with
dyadic shift v. Elsewhere use v = 0. For each such term
the threshold multiplier on the input lane is

    2^j · 2^(e−m) · 2^s · 2^v = 2^(j+e−m+s+v).

By [laneTheta_cl_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEventsV2.lean#L480-L485)
the clamped successor threshold is at most this threshold.
The [fee decreases with the threshold](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPDiagLemmas.lean#L54-L58),
so the read at cl(r,j+e−m+s+v) suffices.
This argument uses a common nonnegative factor throughout
and never divides by the terminal count or stage factor.

If a later time is missing from the suffix, the current and
next full-route tests both fail and all successor lanes then
have physical threshold zero. If the current block itself
fails [retention](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainBins.lean#L65-L78),
[fullFrom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsPhysicalRun.lean#L102-L108) fails now.
Taking lane zero next gives the exact linear coefficient F/N
by [fee_zero](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPDiagLemmas.lean#L45-L46).
For r = 0 the retained form reduces to the same payment by
the tent sum. The local inequality treats v as given. The
[quota comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductPairsV2.lean#L2870-L2888) and the bound
on the remaining continuation are separate uses of the physical law.

For a concrete check take the target at 0 following zero bits,
one copy of it and two labels that start at 1. Give each of
the latter the first twelve bits encoding 1027, then 1000.
The [step rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Population.lean#L10-L11) puts them at
(2^12+1027) mod 2049 = 1025 at time 12. Both send and
then stay silent in this block. It is retained, with arrivals
2, charge 1 and A₃ = 0. The contribution j+e−m is j.
See also [Product events §1](Uniform2754WorkerThreeProductEvents.md#1-three-counts-in-a-block)
and [its physical row](Uniform2754WorkerThreeProductEvents.md#4-one-physical-row).

## 2. A necessary and sufficient finite test

Fix a group, an exit (a,c) and a profile. Separate the left sum
into masses at t = 0,…,20 before clipping. At a retained pick the
nonzero weights have 1 ≤ t ≤ 20. Indeed e ≤ m ≤ 4, and at block
zero e = m = 0 with −4 ≤ s ≤ 0 whenever its weight is positive.
All nonretained mass goes to t = 0. Let Pₜ be the cumulative mass
through t. Let Uₜ be the cumulative sum of the **integer**
edgeVec entries through t over all edges of this exit, zero if
there are none. It suffices to show

    2^60 Pₜ ≤ Uₜ        for 0 ≤ t ≤ 20.                           (2)

The clamp is increasing in the increment, with output at least zero.
Thus Y decreases weakly, including across 0, and Y(20) ≥ 0. For any
sequence with cumulative sums Cₜ its payment is

    C₂₀ Y(20) + Σ_{t=0}^19 Cₜ (Y(t) − Y(t+1)).

Apply [sum_antitone_le_of_prefix_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEventsV2.lean#L762-L771)
with n = 20 and sum over exits. This proves (1), including r = 0
and arbitrarily large v, from (2).

Conversely, fix an exit and t. Choose r = 5, v = 0, pay one on
lanes ≤ t at this exit and zero elsewhere. These choices satisfy
all hypotheses and read precisely (2), since cl(5,j−5) = j for
1 ≤ j ≤ 20. This also explains why one need not test 49 lanes,
vary v or assume a convex continuation.

## 3. Count the left side without enumerating rosters

### 3.1 The labelled product

For each label its pick index ranges independently over the non-dark
entries of [choices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainBinsProfile.lean#L12-L14). They are
all [plain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsPairChoice.lean#L18-L29), so shape and run
agree. The [lists](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsProfile.lean#L47-L52) give, with
multiplicity one, an initial streak ending at j = 0,…,4 for a
center. Each other label chooses any allowed date t and a visit,
send or join ending at j = t+1,…,4. The split into early and late
lists partitions the dates. By [starts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsInitial.lean#L12-L13)
and the block lookup these are all the cases.

| g | Block and width | N | Alphabet | First allowed date |
|---|---|---:|---|---:|
| 0 | 0 | 255 | top | 4 |
| 1 | 1 at 16 | 255 | second | 3 |
| 2 | 1 at 32 | 255 | second | 2 |
| 4 | 2,…,7 | 1,445 | middle | 0 |
| 5 | 8,…,10 | 2,025 | last | 0 |

For a center divide the copies of its atom at boost one by 16.
For an entrant divide half those copies by 32768 and multiply
by the following profile at t. These follow from
[unitCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActive.lean#L10-L19)
with [the two denominators](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActive.lean#L62-L73).
Ordinary entrants have profile (1,1,1,1). Role 1 has one older
entrant with (2,1,1,1). Role 2 has one fresh entrant with
[spike d](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryProfile.lean#L9-L11), in order of d,

    (4,2,1,1), (0,4,2,1), (0,0,4,2), (0,0,0,4).

In role 2 any older entrants are ordinary because sw is false.
Thus permuting the labels to place the marked one first gives
a bijection of pick and word tuples preserving each weight and
the coordinate maximum. There is no factor m for choosing the
marked label. It was specified in the roster. In role 1 the
m−1 unmarked labels can be any mixture of free and fresh.

Use formal variables X for .two and J for .one in the count,
and Z for a send. A survivor carries neither exit variable.
By [output](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainHistoryFlow.lean#L27-L29),
[finalBit and wide](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsSegment.lean#L13-L24) and
[blocks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754DeltaReturn.lean#L7) a departure or visit is short
(.one) at date 0 only, a send at dates 0 and 1 only. Other
departures, visits and sends are long (.two). An initial or joined
streak ending at 4 survives. This includes a join at 3 with no
following date. By [atSlot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsRun.lean#L23-L29) and
[the live test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsEvents.lean#L14-L25) these survivors
are exactly the labels live at 3. Hence i = k + m − a − c,
also by [conservation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActiveShape.lean#L35-L48).
The parameter names of [destCounts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActiveShape.lean#L27-L38)
run in the opposite order. Its first count after the size is
.one and the second is .two, so use `destCounts (k+m) c a`.
Both the shift mixture and the test for an end survivor are now
fixed by the exit coefficient.

#### From an indexed choice to its price

For a fixed label each nondark list index contributes once.
The number of copies enters through the weight of this single
index. To see the normalization directly set
C = (run.atom 1).copies and use localCost in §1. The dark
branch is impossible by Pick. At a center normalizedRate is
one, so the factor is C/16. Elsewhere only the free, older
and fresh cases occur. The rate is p(t)/4096 with p the
profile above, so the factor is

    C p(t) / (16·4096) = (C/2) p(t) / 32768.

The division by two here is exact in integers. To check this
and each word test, write the fields of an
[Atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29RowAtom.lean#L8-L14) in the order
(lo,hi,visit,copies,stay). Substitution into
[streak and atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsRun.lean#L31-L39)
gives this list at boost one.

| Run | Range | Atom |
|---|---|---|
| initial j | j < 4 | (0,j,j,2^(3−j),0) |
| initial 4 | | (0,4,4,1,1) |
| joins t j | t < j < 4 | (t+1,j,j,2^(4+t−j),0) |
| joins t 4 | t < 4 | (t+1,4,4,2^(t+1),1) |
| visit t | t < 4 | (0,0,t,16,0) |
| send t | t < 4 | (t,t+1,4,16,0) |

Indeed an initial calls streak at l = 0 and a join at l = t+1.
At j < 4 the exponent in Lean is (3−j)+l, where the natural
subtraction loses nothing since j ≤ 3. Substitution for a join
gives 4+t−j ≥ 1. At j = 4 the exponent is l, at least one for
a join. The last two rows have C = 16. Thus all entrants have
even C. At boost two only the send's copies change, to 32.
This change is used in none of the first three atom fields
that determine the offer. In particular a send has integer
weight 8 before its profile and exactly one shift in Z.

For the event calculation, read the four slots n = 0,…,3.
An initial run follows while n < j and departs at n = j if
j < 4. A join is silent for n < t, enters at t, follows for
t < n < j and departs at j if j < 4. Afterwards both runs
are silent. A visit or send has its named event at t only.
The central predicate is true exactly for follow and depart.
Consequently the central dates are [l,j] intersected with
{0,1,2,3} in the first four rows and empty in the last two.
The entry event of a join is **not central**. Its live flag
is nevertheless true, as is the flag of a follow. At slot 3
this gives a survivor precisely for j = 4, including the
boundary join t = 3. A departure at 3 instead counts for
occupancy but gives an exit.

For a nonsurvivor, finalBit−1 is j on a streak and t on
a visit or send. The radius is one except on a send, where
it is two. Substituting these into blocks gives .one iff
the final date is 0 or the date is 1 and the run is a send.
This derives the exit variables of §3.1 and also explains
why a join cannot give a short exit.

### 3.2 Whole words and occupancy

Here are the details connecting
[Product steps §5](Uniform2754WorkerThreeProductSteps.md#5-counting-the-detailed-rows) to this left side.
Read each word using [word and digit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Alphabet.lean#L6-L7).
At coordinate d let T_d be one plus the largest digit attained.
For a raw offer w set w′ = min(w,T_d). Every target digit u
satisfies u < T_d, so u < w iff u < w′. This includes w = 0.
Taking the maximum over labels commutes with the clip because
it is increasing and fixes zero. Each digit is at most the cap,
so T_d ≤ cap+1 by [cap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29PathWord.lean#L8-L11).
In particular, an unconditional offer of cap+1 always becomes T_d.
By [offerAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Synthetic.lean#L9-L11),
[select](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29RowAtom.lean#L14),
[vec](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Admitted.lean#L8) and
[the atom formulas](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsRun.lean#L31-L39), a tested slot
offers digit plus one. The boost argument of atom changes a copy
count only, so the use of boost two in outcome does not double
any signal or charge.

Let y be the [coordinate maximum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Dep.lean#L11) of those
clipped offers, zero for an empty roster. At any grid point x
in the integer box [0,T], write F(x) for the number of alphabet
words with digits strictly below x in all four positions.
The [admitted count](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Digits.lean#L60-L62) is F(y), since
(4h+d) mod 4 = d. Put

    H(x) = Σ_{j=0}^11 bin(N,F(x),j) Z^j,
    Δ_d H(x) = H(x) − H(x + unit_d),

extending H by zero above the box. On such functions write S_d
for summing x_d from y_d through T_d, leaving the other three
coordinates fixed. Then S_d Δ_d G equals G evaluated at y_d
minus G at T_d+1. The latter vanishes even after differences
on any other axes. In particular at y_d = T_d the sum has just
one term. Operators on distinct coordinates commute.
Eliminating one coordinate at a time gives

    Σ_{y≤x≤T} Δ₀Δ₁Δ₂Δ₃ H(x)
      = S₁S₂S₃ Δ₁Δ₂Δ₃ H(y₀,x₁,x₂,x₃)
      = S₂S₃ Δ₂Δ₃ H(y₀,y₁,x₂,x₃)
      = S₃ Δ₃ H(y₀,y₁,y₂,x₃) = H(y).

The sums are signed polynomial sums, so this identity holds
coefficient by coefficient. For each x the condition y ≤ x
now factors over labels. For a half-open interval [l,j), let
C(l,j) count whole words passing those digit bounds only.
In particular C(l,l) = N. No independence of digits is used.

Fix a run and substitute its [atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29ContactsRun.lean#L31-L39) in
[offerAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Synthetic.lean#L9-L11), using
[select](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29RowAtom.lean#L8-L14) for the half-open interval. At a date d
outside [lo,hi) with d ≠ visit the zero offer always passes.
Inside [lo,hi) the inequality digit+1 ≤ x_d is exactly
digit < x_d. At d = visit < 4 the clipped full offer passes
precisely when x_d = T_d. There is no overlap between visit and
the tested interval in any of the six rows. A visit field of
4 never fires. The number of passing words is therefore
C(lo,hi) times the full-offer indicator when present.
Multiplying this count by the copies in the first two rows
gives the center terms, including C(0,0) = N on immediate
departure. For each join the two half-copy weights are
2^(3+t−j) at j < 4 and 2^t at j = 4, with C(t+1,j) words
before the full-offer test. A visit tests the empty interval
and hence has N words. A send tests just [t,t+1) and has
C(t,t+1) words. Its extra Z records wide = true, independently
of how many words pass.

Forbidding a central date removes the whole run, for every
word, exactly when its central dates meet M. In particular a
join departing at t+1 has **one** central date and an empty
digit interval. Using the tested digits alone would miss this case.

For M ⊆ {1,2,3} forbid central occupation at all dates in M.
At x form the following polynomials, with the exit variables of
§3.1. A streak from l ending at j includes the departure date in
its occupied interval [l,j]. Omit it if that interval meets M.
Otherwise its factor is

    2^(3+l−j) C(l,j) [xⱼ = Tⱼ] · (exit variable)    if j < 4,
    2^l C(l,4)                                      if j = 4.

Here the first case tests [l,j) and makes a full offer at j.
A center factor A_M is the sum of these with l = 0. For a date t
the entrant factor is half the streak sum with l = t+1, plus

    8N [xₜ = Tₜ] · (visit exit variable),
    8 C(t,t+1) Z · (send exit variable).

Visits and sends do not occupy a center. A join does not occupy
one on its entry date. Thus none of these three possibilities
introduces a test at t for membership in M. Sum over the allowed
dates weighted by the given profile to obtain B_M for an ordinary
entrant and B′_M for a marked one. If w = 1 for a marked role
and 0 otherwise, the labelled sum at this x and M is

    P_M = A_M^k B_M^(m−w) (B′_M)^w.

These are ordinary powers. Distinct ways for labelled factors to
supply an exit occur separately in the product expansion. The
condition at slot zero is k > 0 by
[pattern](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2754ChainActiveShape.lean#L59-L68). When k,i > 0 the
remaining retention test has indicator

    Σ_{M⊆{1,2,3}} (−1)^|M| [every date of M is unoccupied].

Indeed for a particular tuple this is (1−1) raised to the number
of unoccupied interior dates. For k = 0 or i = 0 retention is
impossible.

### 3.3 From coefficients to cumulative masses

Take the X^a J^c coefficient of

    Σ_x (Δ₀Δ₁Δ₂Δ₃ H)(x) Σ_M (−1)^|M| P_M(x).

Set it to zero if k or i vanishes. Its coefficient bⱼ at Z^j
is exactly the retained numerator at bin plus send count j.
There is no term above 11+m. Compute the same expression with
only M = ∅ and Z = 1, without testing k or i, to get T, the
total numerator. The tent identity Σ_j bin(N,F,j) = 2048 F
includes F = 0. Subtracting Σ bⱼ from T therefore gives precisely
the nonretained numerator, including visits and sends. The common
denominator for both parts is

    D = 2048 N (16N)^k (32768N)^m.

The factor N per label pays for its word, while the first N is
the outcome denominator. Write R₀ = T − Σ bⱼ and
Rⱼ₊₁ = Rⱼ + bⱼ for j = 0,…,15. For a fixed shift s the last
bin included through t satisfies 5 + j − m + s ≤ t. Consequently

    Pₜ = Eₛ R[clip(t − 4 + m − s, 0, 16)] / D.                    (3)

The argument of R here uses integer subtraction, including for the
higher shift. In particular P₀ = R₀/D, even at s = −4. With no
end survivor the raw prefixes are constant, so the implementation
can use s = 0 without evaluating a mixture at i = 0.

## 4. Check the actual bank

At the [shared leaf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEBankDefs.lean#L5401-L5410)
the compact shape codes 0,…,4 denote 0,1,2,4,5. The index is
((code·3 + role)·9 + k)·5 + m, less than 675. Its mixed-radix
remainders recover m, k and role in order. The
[binary tree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommon.lean#L148-L160) reads the low
bit first. In a subtree built at base b, stride s and depth n,
looking up j < 2^n gives the leaf at b + sj. This follows by
induction using j = (j mod 2) + 2⌊j/2⌋. The explicit first seven
levels put the remaining three at base j mod 128 and stride 128.
The replay checks this wiring including each of the 128
[subtrees](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductEBankDefs.lean#L5415-L5420).

In a [packed edge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Uniform2752FinalPProductCellCommon.lean#L410-L432) the two
low nibbles give a,c. The next 21 bits mark nonzero digits at
t = 0,…,20. Read their 60-bit values in increasing order of t.
The first bit handles the flat weight. Each later bit t supplies
shift index t−1, which edgeVec reads back at t. The
[decoder](scripts/Uniform2754WorkerThreeProductEdges.py) checks
distinct exits in every group and exhaustion of the packed
values. Missing exits have all digits zero.

For every t let Mₜ be the largest Pₜ among the applicable profiles,
a singleton except in role 2. Direct integer evaluation gives

    0 ≤ Uₜ − 2^60 Mₜ < 1.                                         (4)

To reproduce it, run from this directory in a Git checkout containing
the pinned revision, with the same alphabet.

```sh
python3 -IB scripts/Uniform2754WorkerThreeRankStep.py
```

The [check](scripts/Uniform2754WorkerThreeRankStep.py) first
verifies the exponent in §1.1 at all 2049 relative starting
sites and all 16² pairs of four-bit strings. At each date
subtract twice the target site from both child coordinates
modulo 2049. The target children are then 0 and 1. The chosen
helper child contributes one if it lands in this pair, less
one if its parent is central, exactly the per-label difference
in [added](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c8d4922e310e701005fe09f0a6313a51bcb9e606/src/Alias29Tree.lean#L8-L9). The 524,544 cases give
523,008 unused labels, 1,024 incoming labels and 512 sends.
It checks the two-send example too.

The replay computes
the local factors in a second way. For each run it evaluates
the four slot events, including the live and central predicates,
and both atom boosts. For each **individual** word it constructs
the clipped offer tuple. Start with a histogram of those tuples
and sum along one axis at a time in increasing order. After the
first d sweeps each entry counts offers bounded on those d axes
and equal on the others, by induction on d. After four sweeps it
counts the passing words at every corner. The same procedure on
digit-plus-one tuples gives F(x). The check forms the full
16-term signed difference at x, using the literal integer tents
checked for every 0 ≤ F ≤ N at all three radices.

For each nonzero corner and each of the eight masks it drops
runs whose central bits intersect the mask, multiplies the
remaining word counts by the integer units and the send shift,
then adds by exit and date, keeping centers separate. These
are the inputs used for the products. At **each** of these
corners and masks it also compares the resulting factors to the
interval calculation in
[ProductSignals](scripts/Uniform2754WorkerThreeProductSignals.py).
The ordered lists of nonzero corner differences must agree
through exhaustion. The five shapes use respectively 5, 8, 12,
23 and 23 runs. Of 31,314 grid points, 24,958 have nonzero
difference, giving 199,664 factor comparisons.

The same command includes six negative controls at the top corner
of shape 4. Every run is allowed there, every word passes and the
corner difference is H(T) = 2048 N. With slot 1 forbidden, omit
departures from central occupation or add entry to it. With no
slot forbidden, double send copies, omit the send shift, treat
a final-slot join as a long exit or give sends radius one. Each
single change gives a different factor from the interval calculation.
For the radius check it matters that an entrant can send at date 1.

The [product and packing routine](scripts/Uniform2754WorkerThreeProductRank.py)
takes those independently computed inputs to the raw prefixes.
The packing in those counts is exact by
[Product steps §9](Uniform2754WorkerThreeProductSteps.md#9-reproducing-the-integer-rows). In particular the
nonnegative final coefficients sum to at most 4D < 2^188, below
the base 2^192. The signed grid differences are evaluated before
unpacking.

The check does not use the generated rounded rows. It reads the
packed bank from Git and forms the raw threshold indices in (3).
At i ≥ 2 in block zero take lower shift s₀ and denominator i.
The higher numerator is 2·2^(−s₀) − i and the lower numerator is
i minus that. In every other case a single shift suffices. If Q
is D times this weight denominator, test

    0 ≤ Q Uₜ − 2^60 max_profile (Q Pₜ) < Q

by integer arithmetic. Test every exit a,c ≥ 0 with a+c ≤ k+m,
including absent exits. In addition check that the decoded bank
has no entries outside the computed support. Thus a test does
not disappear just because an edge is absent.

| Group selection | Groups | Nonempty | Including profiles | Exits including zeros | Stored edges | Prefix tests |
|---|---:|---:|---:|---:|---:|---:|
| Shape 0 | 9 | 8 | 9 | 165 | 156 | 3,465 |
| Shape 1 | 35 | 30 | 35 | 790 | 580 | 16,590 |
| Shape 2 | 35 | 30 | 35 | 790 | 580 | 16,590 |
| Shape 4 | 69 | 65 | 147 | 1,579 | 1,480 | 72,534 |
| Shape 5 | 69 | 65 | 147 | 1,579 | 1,480 | 72,534 |
| With role 1 restricted to m = 1 | 217 | 198 | 373 | 4,903 | 4,276 | 181,713 |
| Role 1 at m > 1 | 36 | 36 | 36 | 922 | 862 | 19,362 |
| Entire bank | 253 | 234 | 409 | 5,825 | 5,138 | 201,075 |

The replay prints the narrower count as `Roster`, the
additional role 1 cases as `extra` by shape and the full count
as `All`. The group counts can be checked directly. With m from 0 to 4
there are 9+8+7+6+5 = 35 pairs (k,m). Shapes 4 and 5 each
add 8 pairs for role 1 at m = 1 and 26 for role 2. Role 1 at
m > 1 adds 7+6+5 = 18 per shape. Each role 2 group gets four profile tests,
including the zero group k = 0, m = 1. The 19 empty groups are
the five empty rosters, eight groups of shapes 1,2 with k = 0
and m > 0, and six of shapes 4,5 with k = 0, m = 1.
With no centers at shapes 1,2 nobody can offer at date zero.
A lone entrant at shape 4 or 5 cannot offer on all four dates.
In particular a join at zero misses date zero itself.

Equation (4) proves (2) for every fixed profile, hence (1). By
§2 it also proves minimality of each Uₜ on the integer grid.
This statement concerns cumulative sums. A difference of successive
ceilings need not round the corresponding single bin up. Nor is
(4) a one-unit approximation to each profile. For instance, at
shape 4, role 2, k = 0, m = 2, exit (0,1), t = 0 and d = 1,
the floor of U₀ − 2^60 P₀ is 7,159,716,353.
