# Four local failure bounds from the first lists

At a fixed raw coefficient table ρ, key sk, address i and old
table x, replace the whole block J(i) by independent uniform
words v. Let B(v) mean membership of i in its field of the
[failure mask](Uniform2754WorkerThreeFailureScope.md#22-the-arguments-of-the-lean-mask)
after this replacement. The bound is

    Prᵥ[B(v)] ≤ share ℓ,                                           (1)

with ℓ the judge layer. The following table includes **all**
loss and scan terms of (1). The last column is a lower bound
on what remains of the share after using even the full loss.

| ℓ | Search | Offers | Loss | Share | Remaining, in units of 10⁻¹⁸ |
|---|---|---:|---|---|---:|
| 0 | Owner, all three widths | 722181 | 39/2³⁶ + 2⁻⁸⁰ | 9039/(10000·2¹⁹) | 76962290 |
| 1 | HT0 | 898520 | 2⁻³³ + 2⁻⁸⁶ | 8241/(10000·2²³) | 5282258 |
| 2 | HT1 | 1090041 | 2⁻³⁸ + 2⁻⁸⁶ | 8614/(10000·2²⁸) | 206793 |
| 3 | HT2 | 1328199 | 2⁻⁴⁴ + 2⁻⁸⁶ | 6735/(10000·2³⁴) | 799 |

This paper proof gives the data for
[Mask.Local](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752FailureMask.lean#L149-L159)
at `42def88d` under the following local execution premises.
They are the first-pass parts of the indicated image arguments.

1. Use the fixed inputs and initialized frames of
   [Failure scope §§2–3](Uniform2754WorkerThreeFailureScope.md#21-what-is-fixed-at-an-offer).
   A reached call has the indicated tip and join packets, the
   child order and the resumable first-list traversal in
   [Selection §§3–4.1](Uniform2754WorkerThreeSelection.md#41-an-interrupted-search).
   Require this description through the first decisive action,
   also for a call that will return zero. At an isolated owner
   use the same local transitions without an external timeout.
2. Use the menu and capture behavior of
   [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md#3-menus-and-their-price),
   the callback and frame of
   [Upper inputs §5](Uniform2754WorkerThreeUpperInputs.md#5-the-callback)
   and the first-pass root exits of
   [Selection §5](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root).
   Each local operation on live inputs finishes. In particular
   a request for the next child with a pending partner scan
   resumes that scan, and the callback cannot alter its cursor.

No assumption is made that the tree as a whole returns on every
table. We prove that the first pass suffices on the event used
for success. There is no need to specify a successful second
pass or to give it a probability. The argument does not prove
the machine premises in Lean or bound signing time.

## 1. Split off a single draw table

Fix the parameters of (1). Use the blocks in Failure scope §2,
including all operands. Each search supplies its own root
children to its own judge. For instance the HT1 search at
`c+512d` supplies the children to judge 2, which uses leaf c
and tree d. Both children may depend on v.

Let Dᵢ be all draw packets with the indicated judge header, leaf
and tree, indexed by **all** ordered pairs of 128-bit values.
There are exactly `2^256` such packets. In
[the offer code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/sign_image_2752.py#L304-L330)
the header is independent of the two arguments, and four
payload words recover both values in order. At ℓ=0 the same
packet is in [Bₚ](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses).
Identify each pair u,w with the integer `u+2^128 w`. A fixed
reindexing gives a bijection

    (J(i) → Ans) ≃ ((J(i) ∖ Dᵢ) → Ans) × Table (2^256).            (2)

Use the [raw-word equivalence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752CarryTable.lean#L17-L31)
in the second factor. The first factor is the prefix P.
Both factors are nonempty. The split is independent of v.

Choose the incoming carry t before either factor is drawn.
For an upper row use any launch over **all** replacements and
all other free data, taking zero if there is none. For the
owner use tₚ with the same convention as Failure scope. The
higher-tree induction there proves commonality on all launches
and `t < newCT ℓ`. We never restrict the distribution to runs
reaching i. In the upper rows the leaf triples are also fixed
before (2). The key point about the direction of dependence
is that the target comes from a higher path, while the
arguments offered against it will come from P.

## 2. A finite construction on P

Build the following lists bottom up, in any fixed order with
children before their parent. Stop and declare `short` at a
shortage or a repeated retained value as specified below.
All comparisons for repetition are within one list. Do not
inspect a draw word while making the lists.

### 2.1 Sources of entries

* For HT take the [actual bands](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L440-L455).
  Make every tip list in nonce order. At HT1 and HT2 give
  each nonce its two successive calls, using the full first
  reply to form the second address. The retained value comes
  from the second call. At HT0 use the single call. In all
  cases the tip nonce distinguishes entries even if some
  first replies happen to coincide.
* At an owner of height h use the
  [heap profile](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/owner_image_2752.py#L19-L39)
  with n=2ʰ owners. For each of the 4n quarters take all
  five nonce calls at the normalized base, followed by
  degrees 6 down to 0 at each nonce. For each of the 2n
  halves take respectively 25, 17 or 15 entries as h is
  4, 5 or 6. Each uses the indicated pair of quarter zeros,
  then its seven unary calls. Treat the values at **each**
  degree of a given quarter or half as a separate list for
  the repetition test. Finally use 616, 274 or 211 entries
  per owner, one call per ordered pair of half zeros.
  These numbers and the two pair orders are those of
  [Lower inputs §3.1](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs).
  Extra nonces or entries that a running search would never
  ask for are harmless. Their packet spaces are included in P.
  All actually requested entries use the same operands as in
  this construction by the cache invariant there.

Here and below **retained** means the label actually passed on,
including the high residue bits. The quarter and half labels
retain 121 low bits. The owner tip, HT0 tip and all nonroot
joins retain 120. A double HT tip retains 119. In particular
equality of any such two labels implies equality on the low
119 bits of the two relevant full answers.

### 2.2 Joining two lists

Every heap join used here has children of equal capacity m,
including at the shorter part of HT1. Write u for the output
cap, using the offer count at the root. For each j from zero
to m−1 take the pairs with indices

    (j,b) for b=0,…,j−1, then (a,j) for a=0,…,j.

The first group is supplied by the new left entry and the
second by the new right entry. The groups partition the square
because exactly one of `a>b` and `a≤b` holds. Keep matches in
that order. If there are fewer than u declare a shortage.
Otherwise use the first u. At a nonroot join form one answer
per kept pair and apply the repetition test to the resulting
list. At the root keep the ordered **arguments** themselves.
No root draw has been made yet.

Use the actual modulus of the parent. The matching label is
the low 120 bits modulo that modulus at every charged HT
join. In [reduce](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L692-L719)
x14 is the masked high part of these low bits. The OR of
the residue into x15 does not modify x14. The last multiply
by the weight of the high limb uses x14, as proved in
[Selection §3.2](Uniform2754WorkerThreeSelection.md#32-matching-an-entry-and-removing-duplicates).
A tip retaining only 119 bits has parent modulus one. Owner
tip labels use [the low byte](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/owner_image_2752.py#L97-L111)
and the higher owner joins use the same reduction with the
appropriate power of two. This distinction between the
matching and stored values is needed in the probability
calculation.

## 3. Count on independent lists

Prepare an independent 256-bit word for every potential list
entry and, for the double tips, another independent word for
the first stage. Include all eight degrees of each quarter
and half. The index of a word is its site, stage or degree
and ordinal in its list. All list lengths are specified by
the caps, even if a shortage might prevent a list from being
formed. Call this the independent experiment.

### 3.1 Equality through the first stop

The construction on a uniform P and this experiment have
the same probability of declaring `short`. Run the latter
with exactly the same stops as §2. To see the equality, at
each query before stopping its physical address is determined
by the preceding answers and is new.

* Sites, layers, stages, heights, nonces and tree numbers
  are separated by [the packet fields](Uniform2754WorkerThreeSelection.md#31-leaves-and-joins)
  and [the owner block](Uniform2754WorkerThreePhysicalMenu.md#21-the-addresses).
  In particular a double tip retains its nonce in the
  second header. The first call at a quarter has its nonce.
* A unary at the same site and degree has distinct inputs
  because the previous list at that site passed the test.
  The two modulus-one levels in the owner menu use distinct
  ordered index pairs. With distinct values within each
  child list these yield distinct ordered operands. The
  quarter and half packet separation includes the case
  of a zero spare operand, by
  [Repeated menu labels §2](Uniform2754WorkerThreeNonceRisk.md#2-which-functions-are-fixed).
* The same ordered-pair argument applies to each heap join.
  No distinctness between left and right is required. The
  full payload recovers the ordered values. For example
  [the HT pair writer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L679-L691)
  writes all four limbs. The owner tip uses both high bits
  as well as the four low limbs, by
  [the owner-root packet](Uniform2754WorkerThreeRingTrace.md#31-the-actual-ordered-root).

Consequently any fixed possible prefix of r answers through
a stop or completion has probability `2^(−256r)` in both
experiments. Indeed the earlier answers determine all the
addresses, and the prefix specifies r distinct cells of P.
Summing the disjoint stopped prefixes proves the equality.
No claim of fresh samples is made after a repeat. There is
also no conditioning of an entire pair-count estimate on
the previous comparisons.

### 3.2 Which events to sum

On the full independent arrays, take two kinds of events.

* Count a repeat of low 119 bits within any retained list.
  For a list of length u this has probability at most
  `binom(u,2) / 2^119`. The two-stage tips use only the last
  answer in this test. Count each possible list separately.
* Count a shortage at a join on the full arrays of its two
  children. Use the specified match test and output cap.
  If that join is reached in §2, the arrays there have
  exactly those entries. Which pairs a child used to get
  its values is irrelevant, since the independent array
  is indexed in **output order**.

A first stop implies at least one of these events. A repeat
can happen after computing only part of its list, with the
same implication. The union bound is over the unconditioned
full arrays. In particular different joins need not be
independent.

### 3.3 The three HT trees

Number the trees by j=ℓ−1. For the repeat count sum
`binom(u,2)` over all nonroot sites, with u the
corresponding cap. To price shortage, take one slot for
every entry of every nonroot list and give the slots
independent uniform low 120 bits from their raw answers.
Use those bits of the last answer even at a double tip.
That tip is only used at modulus one.

At every charged join take the slots of its left and right
children as the fixed sets of
[JoinTails.Fixed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752JoinTails.lean#L294-L309).
They are disjoint, and the two sizes, modulus and threshold
are exactly the profile of [TreeSites](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752TreeSites.lean#L48-L74).
In HT1 the last eight depth-seven sites have modulus one.
For any modulus-one join u≤m², so it cannot be short on two
full lists. These statements also follow by reading the
exclusive bounds of the bands in §2.1, with children of a
heap index k at 2k and 2k+1.

Apply [Fixed.any_short_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752JoinTails.lean#L364-L374)
at N=2¹²⁰ to all the charged joins. This bound already pays
for incomplete residue blocks. No uniformity of a residue
modulo 17, 120, 124 or 131 is assumed. The results are

| Search | Charged joins | Modulus one | Pairs in repeat bound | Shortage bound |
|---|---:|---:|---:|---:|
| HT0 | 255 | 256 | 134653466 | 2⁻³³ |
| HT1 | 247 | 744 | 108604602 | 2⁻³⁸ |
| HT2 | 255 | 256 | 144008104 | 2⁻⁴⁴ |

The last column uses
[exponent j minus eight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752JoinTails.lean#L18-L39).
Each pair count is below 2²⁸, so the repeat contribution
is below 2⁻⁹¹, within 2⁻⁸⁶.

### 3.4 The owner trees

Use [Shortage.profile](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2754Shortage.lean#L46-L62)
at n = 16, 32, 64. Here the two menu levels can be included
as modulus-one joins because their order is exactly the
pair order of §2.2. The half cap is at most 5² and the
owner cap at most the square of the half cap. These levels
have no shortage. They still contribute to the repeat sum.

At every other join the two full child lists have independent
uniform low b bits where the modulus is 2ᵇ. Its shortage
probability is `short b m u`. Sum it with multiplicity 2ᵈ at
depth d using the [individual estimates](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2754Shortage.lean#L12-L38).
In units of 1023/2⁴⁶ this gives

| n | Contributions by depth | Total units | Pairs in repeat bound |
|---|---|---:|---:|
| 16 | 1 + 2 + 4 + 8·4 | 39 | 112897970 |
| 32 | 1 + 2 + 4 + 8 + 16/8 | 17 | 111270690 |
| 64 | 1 + 2 + 4 + 8 + 16/2 + 32/8 | 27 | 111633538 |

For the last column a profile entry (b,m) at depth d
contributes `2^(d+1) binom(m,2)`, multiplied by eight when
b=0 to include **every degree**. The first three depth contributions are shared across
widths. Each pair count is below 2²⁸. Hence

    Pr[short] ≤ 39 · 1023 / 2^46 + 2^−91 < 39 / 2^36.

Here all the owner block functions are being resampled.
A stronger estimate with most of those functions held fixed
would be a different question. This direct count accounts
for dependent menu inputs without assuming that a list of
owner tips is independent on the physical table.

## 4. Supply the offers without entering the second pass

Assume §2 completes. The following claim is about the
resumable traversal in premise 1.

**Prefix claim.** Requests from the parent for up to u
successive outputs of a nonroot frame return the corresponding
prefix of §2, in finitely many local operations, without any
transfer to the full handler. A frame need only produce as
many outputs as the parent actually asks for.

At a tip the next entry is the next nonce or menu index.
The old length is strictly below the cap before each of
the indicated requests. For an owner the cache computes
the same quarter and half values as §2 even when the
right and left computations are interleaved.

Induct from the two children. At step 2j the frame requests
left entry j and compares it with right entries below j.
At step 2j+1 it requests right entry j and compares it with
left entries through j. The
[continuation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L600-L665)
saves the next partner even if the last comparison matched.
Resuming consumes that suffix before seeking a new supplier.
Thus every comparison appears at most once, in the order
of §2.2. Any demand through match u is met by the end of
step 2m−1, because the two full lists have at least u
matches. Obtaining the child entries through this step
takes at most m requests to either child, covered by the
induction hypothesis. Before supplying the r-th output,
1≤r≤u, the frame itself has r−1 entries, so its cap test
also passes. No child is asked for entry m. This proves
the prefix claim, including when match u is the very last
comparison of the square.

Apply the same reasoning at the root with u equal to the
offer count. For every continuing callback one more offer
can be supplied until the counter runs out. Entry values
within a list are distinct, so the duplicate flag stays
clear at all of these exits. It follows from
[the root exits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L853-L895)
that callback one selects the current pair. A refusal at
the limit terminates, and a continuing zero on the last
offer leaves no more offers. A callback zero before that
point is not a zero of the whole call.

In particular, no completion, filtering or second-pass
ordering is needed on this event. Outside `short`, an
acceptance before the limits gives a finite first exit
at one, even for an owner never reached in a real sign.
This proves the needed termination implication for the
zero bit in
[Changing the base §4](Uniform2754WorkerThreeRebase.md#4-the-physical-search-in-normalized-coordinates).
For the upper rows only completed zeroes are witnesses.
The same prefix rules apply up to that exit.

## 5. The row and its cover

Define the [FreshRetry.Row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/FreshRetryRows.lean#L15-L36)
on `Ω = J(i) → Ans` by (2), taking the non-draw table
as prefix and the draw table size to be `2^256`.

* Its `short` is the event of §2. On this event take as
  addresses the first u indices in the draw table in
  numerical order. This defines an embedding for **every**
  prefix, since `u < 2^256`.
* Otherwise use the u ordered pairs from the root, in
  their generated order. All left values are distinct
  within the left list and likewise on the right. Distinct
  index pairs are therefore distinct arguments. The
  packet encoding gives an embedding. This entire list
  was calculated without reading the second factor.
* Take `State = Unit`, initial state and next state the
  unit value, `request` constantly t and `wide` constantly
  false in [CarryPath.Policy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752CarryPath.lean#L85-L107).
  The initialization needs no outside draw answers.

On a nonshort prefix these are the actual successive draw
addresses through the first decisive result by §4. On
the same 256-bit reply
[accept_strict_eq_ok and bad_iff_offered_sdiff_selected](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752DrawJudge.lean#L61-L82)
identify the issue and refusal cases. An unmatched carry
or cutoff miss takes only one offer, a matched unscreened
word also takes one of fourteen refusals, and an accepted
word issues immediately. Compare with
[exhausted](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/HonestRetryTape.lean#L19-L31)
starting with both counters full. In particular an issue
on the very last offer is still an issue.

Consequently, if `short` is false and
[stops](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752CarryTable.lean#L33-L36) is false,
the isolated search issues and no upper witness can have
a completed zero. For an upper witness the carry and
prefix are the ones just proved, even when some other lower
address supplied the message leading to that witness.
For a leaf the bit is one, whether or not a complete sign
ever reaches p. The additional `clear` test can only remove
leaf failures. We have proved for **one** row per i,x

    B(v) → short(v) ∨ stops(v).                                    (3)

This includes a duplicate veto, since it is impossible
off `short`. No multiplicity for possible extensions
occurs in (3). The implication is pointwise in v.

Sections 3.3 and 3.4 give the [loss bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2753ScreenRates.lean#L45-L52).
Apply [Row.le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/FreshRetryRows.lean#L40-L59) to (3) to
obtain (1). These are the four
[Bounds fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752FailureMask.lean#L177-L186)
for the specified L and Wρ. Then
[Failure scope §5.1](Uniform2754WorkerThreeFailureScope.md#51-average-the-law-before-using-the-general-theorem)
gives the seven inequalities on the joint key. This
construction bypasses a comparison with an older judge or
a separately sampled oracle for the owner search.

## 6. An independent numerical check

For a fixed prefix, the scan words at its u distinct
addresses are independent uniform words. Put
`K = floor(2^24/131) = 128070`. In a
[census row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752ScreenCensus.lean#L24-L41)
write N for `nx`, S for **screened** and C for
`carries`. Use the 2,752 entries, including C=54398 at
ℓ=0. By [the gate and judge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752Judge.lean#L123-L151),
`K N C < 2^144`, and the low 144 bits have K disjoint
intervals of N values for the fixed carry. Each has S acceptances
by [counts and unrank_bij](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752ScreenCensus.lean#L65-L85).
The per-word issue probability is
`p = K S / 2^144`. Conditional on a hit the refusal
probability is `r = (N−S)/N`.

If the scan exhausts, either all u words have no issue,
or the first fourteen hits exist and are refusals. Fixing
the set of hit positions, those fourteen decisions have
probability r¹⁴ when there are that many hits. Thus for
each prefix

    Pr[stops | P] ≤ (1−p)^u + r^14.

The table at the start subtracts this upper bound and the
full loss from [share](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/src/Uniform2752CarryTable.lean#L61).
No independence between the shortage and the stopping
event is used.

Run `python3 -IB scripts/Uniform2754WorkerThreeLocalRows.py`
from this directory with the pinned revision in Git.
The script reads the heap bands, menu profile, match
bounds and census. It checks the child widths, u≤m²,
the 757 charged HT sites and the six repeat totals.
For the power of 1−p it uses binary powering with
upward rounding to a multiple of 2⁻¹⁹² after every
multiplication. All remaining arithmetic is exact and
the reported margins are rounded down. Finally it checks
16,534 prefixes against the square ordering on all pairs
of binary lists of equal lengths one through five.
On two lists of length two over four values it also
checks the stopped construction against all 65,536
binary tables on the 16 ordered pairs. Among the 256
prefixes, 112 have a duplicate child, eight have too few
matches and 136 give two distinct addresses with the
uniform two-word law. The check does not execute the signer.
