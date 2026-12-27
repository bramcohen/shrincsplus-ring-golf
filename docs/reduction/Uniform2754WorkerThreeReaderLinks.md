# Paying for two or three linked public calls

Paper proof for K = 5713. Lean references are at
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
handle when a stage is prescribed.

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
   has just been excluded. The merge packet
   reads the ordered pair in full, so that
   pair agrees.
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
only. A proof that the free and prescribed
parts have the required law, and a bound for
accessing prescribed inputs before release,
remain separate.

## 6. Reproduction

Run `python3 -IB scripts/Uniform2754WorkerThreeReaderLinks.py`
from this directory. The [script](scripts/Uniform2754WorkerThreeReaderLinks.py)
checks (2) for the new rules at the endpoints
of `w=tₙ τ(l)` and `X∈[c,1]`, as well as (3),
the coefficient of (4), the residue count and
the aggregate inequalities in §5. It uses
exact rational arithmetic.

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
