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

1. Start with the fixed inputs in
   [Failure scope §§2–3](Uniform2754WorkerThreeFailureScope.md#21-what-is-fixed-at-an-offer)
   and the frame layout and calling conventions of
   [Selection §2](Uniform2754WorkerThreeSelection.md#2-layout-and-registers).
   For [HT](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L468-L551) and
   [owner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/owner_image_2752.py#L33-L94) each frame has its stated
   links, headers, bounds and modulus, END = START,
   STEP = CUR = 0. Start at the root with x7 = x26 = 0,
   the full offer count and no refusals. Each child has
   this frame as its only parent. Appends extend the
   corresponding entry area by one slot and preserve the
   other live data except the specified flags, links,
   caches and cursors. Use the same local rules on calls
   returning zero and at an isolated owner without an
   external timeout.

2. Assume the following instruction effects on live
   inputs, each taking finite time. A transfer to another
   frame is one such effect. It does not assume that the
   called frame can supply an entry.

   * [seek, join, resume, have](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L600-L638).
     At a nonroot END ≥ LIMIT transfers to `full`.
     Otherwise dispatch to the tip or join. The root
     goes to the join. At STEP = 2j+b take child b,
     with left numbered zero. In phase x7 = 0 a zero
     CUR descends to it, saving the parent state.
     On `resume` use the sibling START for x16.
     A nonzero CUR uses that pointer for x16 without
     descending. The supplier offset is 32j and the
     partner end offset is 32(j+b).
   * [tip](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L563-L597) makes the indicated one
     or two requests at the current index. The
     [owner tip](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/owner_image_2752.py#L97-L129) calls the menu
     with the cache and capture behavior of
     [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md#3-menus-and-their-price).
   * [scan, partner, right, advance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L645-L665).
     Test x16 against the end before reading. Compare
     matching labels and advance x16 by 32 on each read.
     On equality save that advanced cursor and supply the
     pointers in left, right order. On exhaustion increment
     STEP, clear CUR and go to `seek`.
   * [matched, reduce, twins, saved](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L679-L743).
     A root match goes to `offer`. A nonroot match makes
     the join request. Use the packet and reduction rules of
     [Selection §3](Uniform2754WorkerThreeSelection.md#3-what-an-append-records).
     The twin loop checks both stored words at this site,
     sets both TWIN flags and x26 on equality and preserves
     x26 otherwise. The owner tip uses `tip_twins` and
     `tip_saved`. In phase zero the append returns to
     `resume`.
   * [offer and callback return](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L853-L903).
     Check and decrement the offer count, save the live
     registers, call the judge, restore the registers and
     branch on the result, count and flags as written.
     Use [gate, hit, divide, half](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/sign_image_2752.py#L304-L385)
     for the judge's draw and unrank, and
     [starts, next, refuse](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/sign_image_2752.py#L386-L432) for the
     screen and refusal count. Require the frame and
     result of [Upper inputs §5](Uniform2754WorkerThreeUpperInputs.md#5-the-callback).
     In particular the callback preserves the saved cursor
     and does not change the tree's stored entries.

Neither the order of the square nor supply through the
last offer is a premise. Section 4 proves both on the
relevant inputs and excludes `full` and `batch` there.
No behavior after entry to those handlers is needed.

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

For SignerLog also declare `short` on the 257th occurrence
of any one tag within either child list of the root. The tag
is the low 120 bits reduced modulo the root modulus. Count
the two lists separately. Use the reference lengths throughout
§§2–5, including the original offer count, even where the
installed capacity increased. This extra stop is decided
before the judge and uses only P.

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

On the full independent arrays, take the following events.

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
* For SignerLog count a tag with at least 257 occurrences on
  either full prospective root-child list. A prefix crossing
  this threshold also crosses it on the full array.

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

    Pr[shortage or repeat] ≤ 39 · 1023 / 2^46 + 2^−91 < 39 / 2^36.

Here all the owner block functions are being resampled.
A stronger estimate with most of those functions held fixed
would be a different question. This direct count accounts
for dependent menu inputs without assuming that a list of
owner tips is independent on the physical table.

### 3.5 SignerLog bucket stop

Use [IssueBuckets §§1–2](ReaderIssueBuckets2752.md) on the
unconditioned arrays of §3.2. For length n and modulus d
the two lists together cost at most 2nd/2^120 < 2^−98 for
incomplete residues, plus 2^−v for uniform tags. With
A=258(d−1), put

    L = 2^v · 2d · choose(n,257) · (d−1)^(n−257) · A
    R = d^n · (A−(n−257)).

The [shifted bit lengths](ReaderCrossChecks2752.md) prove L<R
except for the equal lengths at HT0. For (n,d,v)=(10611,124,159)
integer division gives

    floor(10L / 2^73746) = 6278871463570635519
    floor( 9R / 2^73746) = 6663328599020809869.

The strict order of these quotients proves 10L<9R.

For the owner the enlarged short probability is at most

    39 · 1023 / 2^46 + 2^−91 + 2^−98 + 2^−191 < 39 / 2^36.

For HT0, HT1, HT2 use e=41,46,52 respectively. Open the
proof of §3.3 at [any_short_le](../../src/Uniform2752JoinTails.lean)
before the weakening in Cover.priced_le. Include the existing
remainder and the bucket event there, keeping repeats separate.

    255 · 1023 / 2^(e+10) + 2^−87 + 2^−98 + 2^−79 < 2^(8−e).

Indeed 262144−255·1023=1279 and the last three terms scaled
by 2^(e+10) sum to less than one. Thus the §3.3 table still
covers shortage together with bucket overflow. The repeat
allowance stays unchanged. Use this estimate only once if the
larger LogCap lists also cover this stop.

## 4. Supply the offers without entering the second pass

Assume §2 completes without declaring `short`. Start in
phase x7 = 0 and use the local steps of premises 1–2.

For SignerLog apply [the indexed prefix induction](ReaderIssueBuckets2752.md)
at the root. Before any required insertion its tag has at most
255 earlier entries. Distinctness excludes an equal pair and
the chain reaches its null tail before the 256th unequal
comparison. The increasing chain returns matching partners
in the order of §2.2. This supplies the same first u offers
for the nonshort case of §5.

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

Induct from the two children. We derive the order from
the local cursor operations. At a join about to start
STEP = 2j+b with CUR zero, the child counts are j+b on
the left and j on the right. This holds initially. While
the parent waits, no other frame can request an output
of the supplying child. That child has j entries. Its
return adds one, at index j, and leaves j+b partners.
The scan therefore runs over indices below j for a newly
supplied left entry, and through j for a newly supplied
right entry. It starts at the partner START.

On a match the [continuation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L645-L665)
saves the next partner address before control leaves the
frame. This is a nonzero pointer, including at the end.
The two child counts stay fixed until exhaustion of this
scan. On resumption the supplying entry and end bound are
unchanged and the scan continues from that cursor. This
also holds across a continuing root callback. Exhaustion
increments STEP and clears CUR, with counts (j+1,j) or
(j+1,j+1) as required for the next step. This proves the
count invariant and the order of §2.2 without repeating
a comparison.

Any demand through match u is met by the end of step
2m−1, because the two full lists have at least u matches.
Obtaining the child entries through this step takes at
most m requests to either child, covered by the induction
hypothesis. Before supplying the r-th output, 1≤r≤u,
the frame itself has r−1 entries, so its cap test also
passes. It is never asked for output u+1. This proves
the prefix claim even when match u is the very last
comparison of the square.

At the root use u equal to the offer count. A continuing
zero before the last offer reaches another match, and
after the last offer it exits without a further demand.
Thus even an early transfer from `seek` on a full child
is excluded. Neither `full` nor `batch` is entered on
this first pass. The argument stops at the first
decisive callback or the last allowed offer.

There is a separate **accept then miss** test. For HT the
[leaf code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L258-L261) uses x26 = 131, but
[tree entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L916-L931) runs the frame setup
**after** that code. It [clears x26](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L545-L551),
as does [owner setup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/owner_image_2752.py#L89-L94).
In phase x7 = 0 the only changes to this flag between
restorations are the writes of one on a full-value twin
at `twins` or `tip_twins`. This is a repeat in a
generated prefix of a single list. Such a prefix is
contained in the corresponding list of §2 by the
induction just proved. Hence x26 remains zero when
`short` is false. Matching residues, or equal values at
different sites, do not set it.

In [the root exits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42def88dbea789555e75762afc764b43ecb60fc9/generators/ht3_image_2752.py#L853-L903), x7 and x26
are saved and restored around the callback. At `accept`
the branch to `miss` for x7 = 0 and x26 ≠ 0 is therefore
impossible off `short`. A return of one selects even on
the last offer. A return of four propagates the stop.
Only a zero tests the remaining offer count for a retry.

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
the reported margins are rounded down. It also checks
16,534 prefixes against the square ordering on all pairs
of binary lists of equal lengths one through five.
On two lists of length two over four values it also
checks the stopped construction against all 65,536
binary tables on the 16 ordered pairs. Among the 256
prefixes, 112 have a duplicate child, eight have too few
matches and 136 give two distinct addresses with the
uniform two-word law.

For the callback check the script uses the
[selection fixtures](scripts/Uniform2754WorkerThreeSelection.py)
and the pinned signer instructions. It runs from the
frame setup to the callbacks with a test budget of two
offers. In each of the six layouts both inputs give
equal matching residues. Only one input repeats full
values within a list. A simulated zero return on the
first offer exercises `resume` through the new demand
and the second match. The test checks the saved cursor,
both flags at the left child and the restored x7 and
x26 even with changed callback registers. It then
checks returns 0, 1 and 4 at the last offer, for 36
exits. Only the repeated fixture turns 1 into 0.
The test supplies synthetic replies and callback codes.
It does not run the judge or a full sign.
