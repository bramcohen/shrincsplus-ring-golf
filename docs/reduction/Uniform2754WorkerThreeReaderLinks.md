# Paying for two or three linked public calls

Paper proof for K = 5713. Direct Lean references are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Reader fees](Uniform2754WorkerThreeReaderFees.md)
for the notation and hypotheses of the posted
estimate. Write

    f = 2^−128,      c = (256/131 + 2^−51) f,
    m = ceil(2^64/131) / 2^185,        p = 2^−256 = f².

## 1. Statement

The reader can pay a larger output test on the
last of several linked requests by using earlier
requests. This is possible even if unrelated
actions, including signs, occur between the
requests. In particular two earlier steps can
pay for a test larger than twice the single
step rate.

The two applications here have r=2 or 3 stages.
They use respectively the double leaf calls and
the final three public-key calls of
[Upper verifier trace §§5–7](Uniform2754WorkerThreeUpperTrace.md#5-leaf-and-nonce).
The terminal tests have the following maximum
probabilities on a uniform 256-bit word.

| Stages | Test | Bound hᵣ |
|---:|---|---:|
| 2 | Fix 119 low bits and the third limb modulo 131 | `4m` |
| 3 | Fix the residue modulo `floor(2^128/5)` | `5f+6f²` |

At each stage in this note require a **first public
read on a free cell**, returning the tape word
there. As in [Deep read §3.3](Uniform2754WorkerThreeDeepRead.md#33-one-move-of-the-free-words),
the fixed data determine the free set. The test
target for an eligible terminal address is fixed
before the tape. A target can be absent, meaning
a constantly false test. Below, a path means that
each response determines the next address by the
prescribed link, and each required first read
occurs on the same public history of at most q
actions.

* When a path occurs in order of its **first**
  reads, incorporate its terminal test into the
  single hit or signal indicator. Use no other
  fee or test on those actions. The right side
  of Reader fees (3) is unchanged.
* When the order differs, the probability of
  **any** terminal match on such a path, for
  both families combined and `q≤2^127`, is at
  most `5q f²`. This part uses the separate
  [`perAction`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalOuter.lean#L14-L20)
  allowance. No terminal match is charged to
  the reader a second time.

These bounds are uniform over all the headers.
The proof of the second uses a full **256-bit**
link with the specified direction. It does not
apply to a link that retains only part of the
intermediate answer. The assertion is conditional
on the free-cell and service properties. Section 5
explains precisely which additional cases to
handle when a stage is prescribed. Sections 5.1–5.3 apply
these properties to the installed law under the linked
image and local comparison hypotheses.

## 2. A reader with a counter in the reward

### 2.1 Rules

Extend the observer that computes the reward in
[Reader fees §§1–2](Uniform2754WorkerThreeReaderFees.md#1-statement).
Give it a nonnegative integer l, starting at zero.
It can use the current pre-step snapshot, which
includes the earlier queries and replies. The
rule and test target at each step must be
determined from the fixed parameters, this
snapshot and l, before the next tape word.
An unframed ask has one of three rules.

1. Use the ordinary g and H with `0≤g≤f` and
   `g+Pr[H]≤c` of Reader fees. Leave l unchanged.
2. Increase l by one. Use zero fee and no test.
3. For `r≥2` with `l≥r−1` decrease l by `r−1`.
   Use zero fee and one test with probability
   at most `1−(1−c)^r` on the current uniform word.

On insufficient l for rule 3 use rule 1 with
zero fee and no test. This defines a total rule
including on inconsistent histories. On every
other observation, including a missing step,
make no change and charge nothing. The observer
has no influence on any answer. In particular
the player does not receive l or any outcome
from these tests.

Form the fee sum and the union of hits with
the signal exactly as in Reader fees, reading
the observations in order and updating l. The
ordered list at the terminal core is sufficient
to define the two fields of this reward for
each fixed tape. The claim is again Reader fees
(3), with the same player, horizon, lifetime,
law and price on the right.

### 2.2 The reserve

At fixed lists and their price X use

    tₙ = (1−(X−f))^n,       bₙ = f n + 1,
    τ(l) = (1−c)^l.

Here `c≤X≤1`. With n steps left, use bₙ if
there is already a hit or the current state
satisfies `seenMain`. Otherwise use

    bₙ − tₙ τ(l).                                                  (1)

At zero l this is precisely
[the old reserve](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveReserve.lean#L38-L54).
At a stopped path the assertion follows from
`0≤tₙ τ(l)≤1` and the unchanged full branch.

Consider an unframed ask with n steps **after**
it. The other transition leaves the digest state
unchanged. If already on the full branch, the
assertion follows by `g≤f`. Otherwise let l′ be
the next counter and h the current probability
of a hit. It suffices to show

    g + bₙ − tₙ (1−h) τ(l′) ≤ bₙ₊₁ − tₙ (1−X+f) τ(l).              (2)

Indeed l′ is determined before the current word.
The new reserve equals bₙ at a hit and uses (1)
otherwise. The next command can depend on that
same word.

For rule 1, writing `w=tₙ τ(l)`, the right side
less the left is

    (1−w)(f−g) + w(X−g−h) ≥ 0.

For rule 2 and for rule 3 we have

    (1−h) τ(l′) ≥ (1−c) τ(l).

In rule 2 equality holds. In rule 3 the two
powers on the left multiply to at least
`(1−c)^(r+l−(r−1))`. Thus (2) follows from
the rule 1 calculation at g=0, h=c. This use
of τ(l) allows the time between linked calls
to be arbitrary.

### 2.3 Digest actions and terminal replay

For any given state and any past-hit flag, the
new reserve equals the convex combination

    τ(l) · old reserve + (1−τ(l)) · bₙ.

On a framed ask or processed sign the same
weights apply at the next state because l is
unchanged. Use [`digest_move`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveMove.lean#L46-L66)
with the existing price inputs in
[Reader fees §4](Uniform2754WorkerThreeReaderFees.md#4-prefix-induction)
on the first term. On the second term just use
`bₙ≤bₙ₊₁`. This includes a framed ask with
a cached reply.

More explicitly, the prefix induction there now
quantifies over the initial l as well as over the
previous hit flag. On taking the first step,
pass the updated counter and disjunction with
the first test to the induction hypothesis.
Splitting off the first fee and the first test
is the recursion defining the ordered observer.
The same timed channels give the same conditional
first transition and the same independent suffix
of the tape. Equations (1)–(2) and the preceding
convex combination handle all branches. The
initial state is unseen, with l zero and no past
hit, giving the original `b_q−t_q`.

The [terminal equality of observations](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L47-L66)
is pointwise at every optional index. Thus the
two ordered folds of the observer give identical
counters, fees and hits, by induction over indices.
Clearing `otherBad` still leaves the replay
unchanged. This proves the fixed-list estimate
and hence the posted one by
[`averaged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLists.lean#L63-L81).
The observer uses no knowledge of the lists,
their price or the later game outcomes. In
particular this extension is compatible with
the internal silent asks of
[Launch price §2.2](Uniform2754WorkerThreeLaunchPrice.md#22-the-internal-tree)
using rule 1.

## 3. Forward links and a sufficient balance

### 3.1 Which actions count

Use a disjoint classification of the relevant
unframed addresses into stages of a two-stage
or three-stage computation. A stage can include
arbitrarily many sites. Fix it and the free-cell
test on addresses before drawing the tape.
An eligible read is a first public use of such
a free address in the history. Require that it
returns the current tape word. A repeat is never
eligible again.

At a nonterminal stage the address and its
full response specify at most one possible
next address, in the next stage of that family.
For a fixed address at this stage and a fixed
candidate next address there is at most one
256-bit response that produces the candidate.
These two properties will be used separately.

At **each** eligible nonterminal read apply
rule 2, regardless of earlier stages. A last
read is eligible for rule 3 if it is an eligible
read at the terminal stage with an ordered
chain of earlier eligible first reads reaching
this exact address. The chain must start in
stage one and follow the links. The snapshot
already contains all the needed first reads
and their answers. This test precedes the
current reply. Apply rule 3 at that read,
using the indicated r. Use a false test when
there is no target. At other terminal reads
take g zero and no test in the reader.

The counter is always sufficient on this
history. For every application of rule 3
choose one witnessing chain, with the current
read as its last element. The r−1 earlier
reads in the chain each contributed one to l.
Between chains for distinct terminal reads
all these earlier reads are disjoint. Indeed
a shared read belongs to just one family and
stage. Its answer forces the next address,
whose first occurrence and answer are unique.
Induction would give the same terminal first
read. Within a chain the stages are disjoint.
Thus at every such terminal read, **including**
this proposed use, the total required is at
most the number already contributed. This
proves availability by prefix induction. It
allows many earlier reads to point to one
address. In that case the terminal test is
still made just once.

### 3.2 The two concrete families

Take the actual forms of
[Upper verifier trace §5](Uniform2754WorkerThreeUpperTrace.md#5-leaf-and-nonce),
including the nonce. At HT1 and HT2 the first
header has kind 1 with the three high bits of
the ordered labels. Its unique successor has
kind 9, the same tree, leaf, layer and nonce,
zero high mask and the entire answer in words
2 through 5 followed by two zero words. Thus
both link properties hold, even over all
sites at once. The last output uses 119 low
bits and the third limb modulo 131. For a fixed
value the count gives probability at most 4m
as in [Reader fees §5](Uniform2754WorkerThreeReaderFees.md#5-exact-rates).

For the key use
[`merge` and `repeatQ`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29PkQueries.lean#L19-L42)
at the fixed root. The three headers are
`0x80003200,0x80003a00,0x280003a00`. The second
and third requests have the entire previous
answer at words 2 through 5, again giving both
link properties. They have kind 10. The first
has kind 2, layer 3 and height 8, distinct
from all lower HT3 parents by
[Upper verifier trace §6](Uniform2754WorkerThreeUpperTrace.md#6-parents-and-the-next-input).
There is no overlap with either double stage.

**Which pair is in the key packet.** For the 2,752-byte
images both operands are 128 bits. The
[value of a search tree in FieldTree.Sr](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/Alias29SrSpec.lean#L67-L78)
does have the wider [FieldTree.Node](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/Alias29TreePackets.lean#L6-L12)
type. That representation does not specify the operands at
the key call. Here is the full path at revision `4c32b783`.

* [RootPackets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/KeygenRootPackets.lean#L12-L20)
  opens [Startup](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/Alias29PkQueries.lean#L6-L17). Its
  [Pair and Nodes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/KeygenRootPackets.lean#L62-L68) give two
  `BitVec 128` values and register pairs x12,x13 and x15,x16.
  At the selected pointers
  [TopCall.node and pair](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/TopReturn2752.lean#L91-L102)
  concatenate exactly the word at offset 8 above the word
  at offset 0. The left pointer is x17 and the right is x18.
  These are the [two chosen pointers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/HT3RootReturn2752.lean#L25-L30)
  in the [final child choice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/HT3FinalPair2752.lean#L23-L25).
  The [signer return](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/TopReturn2752.lean#L189-L199) preserves
  both pointers. The [keygen return](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/TopReturn2752.lean#L210-L224)
  calls `Pk.root` on that pair, or on (0,0) on a miss.
* This also retains the full mathematical child values.
  Both root children are nonroot joins. By
  [Selection §3.1](Uniform2754WorkerThreeSelection.md#31-leaves-and-joins) their projection
  from an answer a is
  `(a mod 2^120) + 2^120 · (word₂(a) mod 131)`.
  This lies in [0,131·2^120), strictly below 2^128.
  The three header bits in the first kind-1 packet belong to
  the input triple at a tip. They are never additional bits
  of either join result.
* On the submitted side the last
  [parent value and bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/VerifierParentBranch.lean#L65-L73)
  give the same range for x. The
  [entry and order](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/VerifierTopSteps.lean#L18-L30) use
  x20,x21 and the parity of x22. The
  [verifier pair](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/VerifierTop2752.lean#L10-L26) orders x
  with `BitVec.ofNat 128 (candidate q m x pk)`. The
  [continuing branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/VerifierTop2752.lean#L38-L44)
  requires the candidate below 131·2^120 too. The rejecting
  branch makes no key request. See also
  [Upper verifier trace §§6–7](Uniform2754WorkerThreeUpperTrace.md#6-parents-and-the-next-input).

Finally [merge_call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/KeygenRootPackets.lean#L196-L201)
uses [Pk.merge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/Alias29PkQueries.lean#L19-L29). By
[query_word](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/Alias29Query.lean#L72-L77), equality of these
packets gives equality of words 2,3,4,5. If they are
a,b,c,d, the ordered operands as naturals are exactly
`(a + 2^64 b, c + 2^64 d)`. This proves injectivity on
the required pairs. No equality of arbitrary 129-bit
tree values is inferred from four limbs.
Put `N=2^128` and `M=floor(N/5)`. By
[the final comparison](Uniform2754WorkerThreeUpperTrace.md#7-root-and-exit)
the terminal test can be on the fixed value
`pk / 5` of the residue modulo M, using natural
division. The sum digit varies with the submitted
pair but lies between 0 and 4. Since `N=5M+1`,
we have `ceil(N²/M)=5N+6`, giving exactly the
stated upper bound `5f+6f²`.

For both families

    hᵣ ≤ 1 − (1−c)^r.                                             (3)

For r=2 use `m/f ≤ 128/131+2^−57` and `c<2f`
in `2c−c²`. For r=3 use `3c−3c²+c³`, which
is greater than `(768/131) f − 12f²`, itself
above `5f+6f²`. Hence any linked path with
strictly increasing first-read indices and a
terminal match gives a paid hit.

## 4. Other first-read orders

At a fixed sample of the sources other than
the tape consider the serviced path. Assume
the prefix determines whether a step is an
eligible read and which address it uses.
A terminal match means the stated test is true
on the response to an eligible terminal read,
**even when the reader did not test it**. Each
such step contributes probability at most hᵣ
conditional on the strict tape prefix. Each
nonterminal step links to any one specified
successor address with probability at most p
when the address to be hit is fixed by that
prefix. Both statements follow by averaging
the unused uniform word.

There is also a useful version for a single
possible later address. After a step, fix an
address J by the data so far. The probability
of an eligible terminal match at J at a later
step in any specified interval of remaining
positions is at most hᵣ. Indeed for each position
multiply the indicator of the first eligible
read at J by its test. The first factor is
known from the earlier answers and the sum of
these factors is at most one on every path.
Sum the conditional bounds. An already read
address contributes zero.

Write `T=q(q−1)/2` and charge only the
following events. For r=2 use u,v for the
first-read indices in **stage** order.

* If `v<u`, fix the two time indices. A match
  at v has probability at most h₂. Conditional
  on the prefix up to u, the address at v is
  known and a link from u to that address has
  probability at most p. Total at most `T h₂ p`.

For r=3 denote the indices by u,v,w in stage
order. Exclude the increasing case. This leaves
the following disjoint possibilities for each
individual path.

1. **`w<v`.** Forget u. Applying the same
   argument to v,w gives at most `T h₃ p`.
2. **`v<u<w`.** For fixed v,u a link from u
   to the address at v costs p. Given the prefix
   through the answer at u the unique successor
   address of v is already known. Use the single
   later address bound there for the remaining
   interval. Total at most `T p h₃`.
3. **`v<w<u`.** For fixed v,u the same single
   address bound after v gives probability at
   most h₃ of a match at its successor strictly
   before u. This event is now known before
   the word at u. The link from u to v costs p.
   Total at most `T h₃ p`.

For instance this last case does not bound the
number of different earlier answers that could
have pointed to a common marked address. It
holds one earlier v fixed and uses the unique
successor in the other direction. The estimate
also does not condition on the submitted path
being chosen. It covers the existence of any
such path in the observed history.

Every step has just one address and eligibility
is known before its answer. Thus no factor for
the number of trees, leaves, nonces or possible
starting requests enters the count of index
pairs. Missing observations contribute zero.
A union bound, also after averaging the other
sources, gives at most

    T p (h₂ + 3h₃) ≤ 5 q f².                                      (4)

Indeed `4m+3(5f+6f²)<20f` and
`q f≤1/2`. If an unordered path ends at a read
already tested under §3, (4) still bounds the
larger event. One need only use (4) on the
part where the reader did not register a hit.

## 5. When part of a path is prescribed

Here are sufficient hypotheses for the
identification step. They also specify what
the sampling of a physical history must
establish.

* At a fixed double leaf and nonce, prescribe
  either no calls or one first call at the
  actual triple and the second call at its
  answer. Prescribe their full replies. All
  other cells of both stages there are free.
  Fix one target projection for the leaf, or
  none if the leaf has no selected value.
* At the key prescribe exactly the three
  successive calls on the selected pair, with
  their full replies. All other cells of the
  three respective stages are free. Use the
  resulting key for the terminal target.
* These choices precede the tape, and the
  conditional law and service give full fresh
  words on the free cells at their first use.
  Compare to the destination on histories
  with full first-read agreement. In particular
  a prescribed response used below must agree
  with the fixed reply.

At an eligible **nonterminal** read consider
the additional event that the fresh output
equals the prescribed response at that stage.
For a double use only the response at this
same leaf and nonce, when present. For the
key use only the response at the corresponding
one of its first two stages. At a given step
there is at most one such 256-bit value fixed
before the current word. Therefore the union
has probability at most `q p = q f²`. Pay this
separately, without an observer test or input
fee on the contributing action.

In the absence of that event, along either
path a free first call forces the next call
to be free. Indeed if it were prescribed, its
input would be the prescribed response at
the preceding stage. The whole 256-bit value
is recovered by the next packet. For the key
the same argument applies from the second
to the third call. This holds regardless of
the order of first public access.

A submitted terminal match now has the following
consequences off the reader hits and (4).

1. At the key a different ordered pair would
   start on a free merge and stay free, which
   has just been excluded. Equality of merge
   packets determines the two 128-bit operands
   in order by §3.2, so the pair agrees.
2. At a double leaf the starting request must
   be the prescribed one at its nonce, hence
   uses the actual ordered triple. The successor
   also agrees, since the first answer agrees.
   If the prescriptions are exactly the completed
   examinations of a successful selection at
   that site, [Selection §6](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part)
   gives the selected entry and nonce from
   equality of the projected value. Include
   discarded examinations in this premise.

In both arguments take first reads on the
entire serviced history. Even if the verifier
executes all stages consecutively, those first
reads may have any of the orders in §§3–4.

Combining the extra event here with (4) uses
at most `6 q f²`. For reference, there is room
for another aggregate event of size `q m³`
within `7 q f²`. This last number is still
below the available `q·perAction` for q positive.
These are upper bounds for the indicated events
only. The following argument supplies the sampling and agreement
properties for these two families in the installed experiment.

### 5.1 What is fixed before a linked read

Use the hypotheses on the images and local comparisons of
[Upper law §3.2](Uniform2754WorkerThreeUpperLaw.md#32-which-records-to-use) and the experiment of
[Machine and extended reader §3.1](Uniform2754WorkerThreeMachineReader.md#31-before-the-service-tape).
Work on finite tables, before testing honest success or a counted
win. Let P be [the preparations before the free move](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation).
In particular P includes the hidden chain sources for this calculation,
the full final replies and endpoints, the upper records, the physical
placements, the player coins and the lower preparations. Exclude the
old free words, the service tape, the realized history and every event
defined by testing that history. Usability is determined at P by
[the record test](Uniform2754WorkerThreeUpperLaw.md#51-one-exposed-sigma-algebra). At an unusable key the
comparison pays one and makes no exchanges. In the rest take a
usable preparation.

For a double tip use the block of its **own tree** in
[the block order](Uniform2754WorkerThreeUpperLaw.md#31-blocks-and-inputs). For fixed incoming
data, a successful record specifies a partial map r of **full**
answers. It contains every attempted examination through return,
including entries later discarded. Duplicated addresses count once.
It also records the selected links to all leaves. By the local
comparison, if two success records agree on their common queries
they are identical. Thus the sets of tables extending distinct
records are disjoint. With M = 2^256 the mass of one such set is
M^(−|dom r|). Conditional on this set every assignment to its
complement has equal mass. In particular selection did not further
filter the complement. This uses the partition by extensions of
possible records, without conditioning on a successful sign on
the table being sampled.

At a fixed leaf the triple is already fixed. Each HT1 or HT2
tip append makes its first request with the current nonce, then
the second at the full first answer, by
[Selection §3.1](Uniform2754WorkerThreeSelection.md#31-leaves-and-joins). On a returning invocation both calls precede
the completed append, including for entries in a partial list
when the first scan is interrupted, by [Selection §4.1](Uniform2754WorkerThreeSelection.md#41-an-interrupted-search).
Reuse adds no examination. It follows that for each nonce the
restriction of r has either no pair or precisely this pair, and
all other packets of those two stages are in the complement.
In particular retaining a prescribed second call at another nonce
would not justify one here. There is one selected projection per
leaf, common to every nonce test there.

A disabled block or one outside all success sets uses the
[singleton rule](Uniform2754WorkerThreeUpperLaw.md#33-the-partition). Its whole table is
fixed and it has no selected target. Do not treat a frozen
site as a selected site with an empty list of examinations.
It supplies no eligible linked read or identification. In the
ordered sampling of successive blocks, later choices see only
earlier records and endpoints. Consequently fixing those later
choices cannot restrict free words of a successful earlier block.

Use the selected HT3 pair, with the default pair in the absence of
a selected HT3 record. The three key stages are disjoint from one
another and from the tree sites by §3.2. At the merge and then at
each prescribed successor draw one full word. These are precisely
[the three key prescriptions](Uniform2754WorkerThreeUpperLaw.md#34-key-calls-and-remaining-cells). Given the
pair, any full table determines the three words by following
its successive requests, so this construction with independent
uniform complements assigns the original probability to each
full table. The key target uses just the prescribed words and
the pair. Equal answers at distinct addresses never identify
two table cells.

### 5.2 One exchange and two uses of the law

Include these complementary cells in the **one** free set N(P)
of [Upper law §5.2](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation). That proof gives
independent uniform words w on N(P) conditional on P, jointly
with the independent q-word service tape d. This includes the
other upper, deep and owner cells in the same move. The change
of base concerns owner packets. It fixes both linked families.
Neither later lower choices nor the decoder consult w.

**Which data the channel reads.** Project P to the exposed
final endpoints, the tree records (including whole frozen
blocks) and the three key replies. This projection omits
the hidden sources H, their chain packet locations and the
chain table assembled in [Upper law §2](Uniform2754WorkerThreeUpperLaw.md#2-draw-the-chains-before-locating-their-replies).
Make a partial map on the linked classes using only this projection.

1. Begin at HT3. Its triples use just the exposed endpoints.
   In the order of [Upper law §3.1](Uniform2754WorkerThreeUpperLaw.md#31-blocks-and-inputs),
   the parent record gives the enable bit and, on success,
   the path and opposite tip fixing the incoming carry.
   The child's triples are again exposed endpoints. These
   are all the incoming data used for the next record.
   Thus two preparations with the same projection take
   the same branches at every level. The map builder has
   no need to run an actual search to decide a branch.
2. On a frozen block copy every linked entry. At a successful
   double site, for each examined nonce form the first packet
   of §3.2 at its endpoint triple and the second packet at the
   recorded full first answer. Insert exactly these two keys
   with their full recorded values. At the key, reconstruct
   the merge from the recorded HT3 pair or its default, then
   form each repeat from the preceding full answer. Insert
   those three packets and replies.
3. The disjoint headers of §3.2 locate the family, site and
   stage. Test the **whole** packet for membership in this
   map. By §5.1 the domain on these classes is exactly the
   fixed set, including discarded examinations. On a linked
   packet outside the domain use the free rule. This proves
   the linked-class decision factors through the projection,
   even though the larger conditioning variable P includes H.

At a linked first public read the channel returns r's full
word at an examined packet, the corresponding
prescription at a key call, the fixed word on a frozen block and
the current tape word at a free cell. This is the nonchain rule of
[Issued leaves §3.2](Uniform2754WorkerThreeIssuedLeaves.md#32-public-reads). No hidden
chain input, unissued cut or future opening is needed to choose
these replies. In particular the channel may answer an examined
request **before** a signature has displayed it. The input tests
on the separate chain and lower classes remain in force. There is
no extra release test on a linked prescription.

**Private uses.** In this service a private read of a free
cell is unreachable, including before its first public use.
The key is built from its three prescriptions. A sign uses
the prepared payload and grants of
[the channel fields](Uniform2754WorkerThreeMachineReader.md#33-channel-fields-on-every-reverse-history). Its linked
data come from the selected records above. An absent record
gives the prescribed absence behavior. No sign performs a
new private tree search or samples from a complementary cell.
All verifier reads are public. Thus a private consultation
uses a fixed response and leaves the public cache alone.
There is no private fallback to either w or d at a free
address.

A physical execution on the completed destination is a
different matter. Any actual query there has the table's
value, hence w′(a) at a free a, at any time. No claim is
made that the service simulates arbitrary failed private
runs. On honest successes the record comparison in §5.3
identifies completed examinations. Completed misses at the same
input lie outside the successful cylinders and hence in frozen
blocks. Indeed an extension of a successful record would agree
with its witness on the common requests, so the comparison of
[a completed zero with a one](Uniform2754WorkerThreeUpperLaw.md#32-which-records-to-use)
would force their return flags to agree.

At each step s let jₛ be its address if it is the first public
read of a free cell anywhere in the service. Otherwise leave
jₛ empty. Private uses create no public cache entry. Include
verifier reads, and count a repeated request only at its first
public use even if the player made that use. The four initial
asks of [the timed channel](Uniform2754WorkerThreeMachineReader.md#34-why-one-address-works) have
empty indices. The nonempty jₛ are distinct. At fixed P they
depend only on d before s, by induction on the channel and
cache. Hence the current word at any eligible read is uniform
conditional on this prefix. This is the filtration needed for
§§3–5, including the test for equality with a prescribed
intermediate at the same stage.

Exchange w(jₛ) with d(s) at all nonempty indices, using the
original service to choose them. Call the result w′,d′.
Recover d from left to right. Its prefix gives jₛ, so read
w′(jₛ) if present, d′(s) otherwise. Then recover the old words
from the exchanged tape positions or the unchanged cells.
This bijection gives the uniform product law for w′,d′
conditional on P. Use **d** for the processed history and
**w′** for the physical destination. The history is not run
again on d′.

At each linked read, on every serviced history, the returned
word equals the destination answer to that same request.
For a first free read this is the exchange. A fixed address
was untouched and a repeat uses its first answer. These are
pointwise statements at the requests made. Agreement that the
physical player and verifier reach those requests also uses
the other classes and issue comparisons in
[the common prefix induction](Uniform2754WorkerThreeMachineReader.md#51-one-union).

### 5.3 Identification on the destination

The exchange preserves every successful record, including
the answer that locates each second packet. Indeed the new
block still extends the same partial map. Earlier records
still supply the same incoming data, so induction in block
order uses the same partition. Every singleton is unchanged,
as are the key calls. This preserves the targets, prescribed
requests and complements even at sites never reached.

After averaging over P use the installed destination marginal
and test honest success there. Honest success supplies an HT3
return even if the player never requested a signature. By
[the actual-sign comparison](Uniform2754WorkerThreeUpperLaw.md#42-agreement-replacement-and-actual-signs) the HT3
record and key calls on the destination are the genuine ones.
At a child with a selected record, the record itself supplies
a successful witness with these inputs and exactly these
examined replies. Apply the local selection theorem to that
witness. This step works **before** proving that any sign
issued through the leaf in question. The witness need not be
a sign on the destination. If a genuine successful visit is
later identified there, its projection is the same record by
the partition and agreement on the common queries. For repeated visits use
[the common-history invariant](Uniform2754WorkerThreeSignerVisit.md#62-induction-over-the-list)
on this one physical destination. This argument does not
transfer a list of physical invocations from the old table.

Now take a matching submitted path at such a site, on the
common prefix, off the charges and exceptions of §§3–5.
A free first request would stay free unless one of the
intermediate equalities occurred. An all-free match would be
charged in order or counted out of order. At the key, therefore,
the submitted merge is the prescribed merge. Section 3.2
recovers both full HT3 child values in order. At a double tip
the first request is the prescribed one at that nonce and
its full answer forces the prescribed
second request. It belongs to a completed examination. Its
projected match gives precisely the selected entry by
[Selection §6](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part). In a descent this
conclusion is used only after establishing the target for
that site, as in [Issued leaves §5.2](Uniform2754WorkerThreeIssuedLeaves.md#52-descent-through-the-four-trees).

In particular the probability calculation for first reads was
made before restricting to a matching path or to honest success.
Conditioning instead on a complete source key for a price quote
could already fix old free answers. The proof of the installed
marginal uses P, and the fresh-read estimate uses the original
tape given the strict prefix. No fresh-word assertion is made
after conditioning on the destination table.

## 6. Reproduction

Run `python3 -IB scripts/Uniform2754WorkerThreeReaderLinks.py`
from this directory. The [script](scripts/Uniform2754WorkerThreeReaderLinks.py)
checks (2) for the new rules at the endpoints
of `w=tₙ τ(l)` and `X∈[c,1]`, as well as (3),
the coefficient of (4), the residue count and
the aggregate inequalities in §5. It uses
exact rational arithmetic.

The limb check decodes the merge payload bytewise. It tests
the zero pair, each of the 256 individual bit positions and
262 pairs in both orders. For the latter use both endpoints
of the low 120 bits for every residue 0 through 130 in the
first operand and its complement within the node range in
the second. The argument for every pair is in §3.2.

For an additional check on the emitted instructions run

```sh
git show 4c32b783b59e7d957bd8ee69056791dbafce6b78:src/KeygenImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeReaderLinks.py --image
```

This uses the [signer replay](Uniform2754WorkerThreeSignerVisit.md#6-replays-across-invocations) interpreter on
the [keygen image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/4c32b783b59e7d957bd8ee69056791dbafce6b78/src/KeygenImage2752.lean#L1-L23).
Start at the selected loads at PC `0x1710` with unrelated
nonzero words after both operands. Check the exact three
packets through the return to `0x1020` and the last HASH
at `0x10a8`. Use the 256 single bits and both orders of the
262 pairs, and start one further run on the miss path at
`0x1728` with nonzero operands in memory. All 781 runs must
give the specified merge, with zero nodes on a miss, and
two successive repeats carrying the complete synthetic replies.
This is a check of the return and packet code only. It assumes
the indicated entry state for each run.

For an order check take two addresses at each
stage. For every choice of links to one of the
two addresses of the next stage, try every
order of all the first reads. Check the balance
at every prefix and test each linked path's
relative order.

| r | Histories | Orders of a path | Terminal uses of rule 3 | Uses with multiple earlier paths |
|---:|---:|---:|---:|---:|
| 2 | 96 | 2 | 80 | 16 |
| 3 | 11520 | 6 | 3216 | 624 |

This finite check allows coincident outputs of
different addresses. The bounds for adaptive
histories are the paper arguments above.

The sampling check uses a separate binary table. There are two
nonces at a double site and one three-stage key path. Every
stage has two addresses. The three key answers choose a family,
a probe order and a final bit. The link requests themselves
depend on earlier replies. In the enabled case prescribe a
double examination up to the first terminal one. Keep the
earlier pair if the second nonce wins. Freeze the entire
double block if neither wins or the site is disabled. Use
a default key input on the disabled branch.

For both settings enumerate all 2^14 tables and 2^6 tapes.
Group by the fixed addresses and records. Check the full
complement size in each of the 2,608 classes. Reconstruct the
partial map from the examined nonce records or frozen block
and the three key words. Compare its entire graph to the
original fixed mask and replies. After a public probe, read
a prescribed key word privately. Check that the map has no
answer for an unqueried free key input and that neither lookup
changes the cache. On the double branch read the private
packet publicly after the adaptive path and check that this
is its first public use. Repeat the initial probe on both
branches. Check preservation of the record and
agreement of every cached word with the destination. Check
that every destination and spare tape occur together exactly
once for each setting. All 2,097,152 input pairs pass. The
cases include a free path meeting a prescribed successor,
an entirely prescribed match, and free matches in both orders.
This tests the exchange and the distinction between examined
and frozen sites. It does not simulate the machines.
