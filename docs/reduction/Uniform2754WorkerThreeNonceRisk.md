# Repeated menu labels at a first owner visit

Paper proof for the 2,752-byte sign image at K = 5713.
Lean references are to
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Lower inputs](Uniform2754WorkerThreeLowerInputs.md)
for the physical menu and
[Changing the base](Uniform2754WorkerThreeRebase.md)
for the installed coordinates.

## 1. Statement

At every packed place p use its physical width n and
evaluate all the quarter and half chains needed by the
**full** owner tip lists of that width. Say `repeat p`
if, at some one site and degree, two different indices
give the same retained label. This includes degree zero,
and includes the labels on the quarter nonce calls. It
does not compare different sites or different degrees.
An actual repetition among the examined indices implies
`repeat p` since each tip list uses a prefix.

Let Vₚ consist of the **full answers** at the five
genuine quarter nonce packets of every one of the 4n
quarter sites at p. The two operands are the genuine
row-two zeros, even at a nonce the signer need never
use. Work before testing any statuses or `All`. Put
`f = 2^−128`.

**Conditional bound.** There is an event G of probability
at least `1−2^−1500`, determined without any Vₚ, such that
on G for every p

    Pr[repeat p | all coordinates except Vₚ] ≤ cₙ f,             (1)

    c₁₆ = 81920,       c₃₂ = 77824,       c₆₄ = 119808.

The other coordinates include **all** the unary and
half-pair answers at p. They may also include the entire
exterior, every other place and independent player data.
Use the original installed experiment of Issue log §1,
with ordinary answers at the cells considered here.
The same result holds on the normalized product before
the status restriction. Fix the exterior first.
The transpositions of [Changing the base §2.1](Uniform2754WorkerThreeRebase.md#21-the-permutation)
take Vₚ to the five zero-base entries at each quarter
site and its complement to their complement. They fix
the unary and half functions, hence G. The inverse
gives a bijection on each fibre obtained by fixing all
answers outside Vₚ. It preserves the uniform law on
the remaining words and the entire list of retained
labels. Thus (1) transports fibre by fibre. Derived
data such as the success bit at p are not separate
coordinates.

In particular, for any events Lₚ each determined without
its own Vₚ,

    Pr[∃ p, Lₚ ∧ repeat p]
      ≤ 2^−1500 + f E[∑ p, cₙ 1[Lₚ]].                           (2)

Indeed split off G's complement once. For each p integrate
(1) against `1[G ∧ Lₚ]` and sum. There is no independence
requirement among the Lₚ. Section 5 gives an application
before a first actual owner visit. The payment must still
be transferred to opportunities in the priced service.

A direct count of repeated labels when **all** addresses
are fresh would miss the conditioning in (1). When a
player has already read part of a unary table, the address
of a first visit can depend on that table. The proof
below fixes the entire table for that choice and leaves
only nonce replies to average.

## 2. Which functions are fixed

Write A for the integers from zero through N−1, where
`N=131·2^121`. For the projection C of Lower inputs §2.1
let ν be its law on a uniform raw word. Its maximum atom
is m. From
[the residue calculation](Uniform2754WorkerThreeReaderFees.md#5-exact-rates),

    m = ceil(2^64/131) / 2^185,
    N m ≤ 1 + 2^−56,                   m ≤ (1−1/64)f.             (3)

Here the retained integer is the low 121 bits plus
`2^121` times the third limb modulo 131.

Fix a packed p and use the sites and widths of
[Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs).
At a quarter site the degree-seven outputs are independent
samples of ν from Vₚ, one per nonce. From a degree-seven
label apply seven functions A → A, one per unary degree
6 through 0. At a half site use the ordered quarter zeros
in the pair specified by P(h) for half index h. First
apply a function A × A → A for the degree-seven answer,
then the seven half unary functions A → A. Each function
is obtained by C on the answers at the specified arguments.

All entries of these functions are mutually independent
with law ν before they are fixed, and independent of Vₚ.
Use the [packet offsets and `Ring.unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L9-L56)
and [`quarter`, `half` and `unary`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L102-L111).
The degrees distinguish an ordered pair call from
a unary call even for a zero second operand. Row and
site distinguish every other pair of functions. Across
nonces at the same site the nonce field distinguishes
the calls. These properties hold at the actual bases
by first fixing the lower table, or at the zero base
by [the permutation](Uniform2754WorkerThreeRebase.md#21-the-permutation).
In particular no entry of these functions is moved
by the permutation. Other cells, including the owner
roots and the judge calls, can be left out altogether
in defining `repeat p`.

The event G is constructed using only the functions.
Two estimates suffice. The first prevents a small set
of inputs from getting too much mass before a given
step. The second bounds the chance of equality at that
step **on distinct inputs**. Equal inputs propagate
a previous equality and will be paid at its first
occurrence.

## 3. Two finite estimates

### 3.1 Mass arriving at a label

Consider the composition of k independent functions
A → A whose entries are independent with law ν, with
`0≤k≤15`. This includes using a line of the half-pair
function, fixing one of its two inputs to any prescribed
y in A. Take **one** line for this estimate. A path from
a quarter's degree seven to a half's degree zero has
at most `7+1+7 = 15` functions. Put

    B = 2^20.

For a fixed terminal label the probability that it has
more than B preimages under the composition is below
`2^−4095`.

To prove this, start with the singleton terminal set
and take inverse images, one function at a time in
reverse order. Given the set S of size l at the next
step, its preceding inverse image has size Z with
distribution `Binomial(N,ν(S))`. The function used
at that step is independent of S. Thus for t ≥ 0,

    E[exp(tZ) | S] ≤ exp(l · Nm · (exp(t)−1)).

Use `a₀=1/256` and `aᵢ₊₁=Nm·(exp(aᵢ)−1)`. Over 15
iterations `aᵢ ≤ (65/64)^i / 256 < 1/128`. Indeed
for `0≤t≤1/128` use `exp(t)−1 ≤ t/(1−t)` by the
power series, then (3) and
`(1+2^−56)·128/127 ≤ 65/64`. Iterating conditional
expectations from the final size back to the
singleton bounds the exponential moment at a₀ by
`exp(aₖ)`. Markov's inequality gives a probability
at most `exp(1/128−4096) < 2^−4095`.

When all these preimage sizes are at most B, the
image of an independent ν input by the fixed
composition has maximum atom at most `Bm ≤ Bf`.
The same is true after placing the result in one
argument of a pair and fixing the other argument.
The estimate concerns a path with prescribed side
values. We take a simultaneous event over the
possible side values below.

### 3.2 Distinct inputs at the next step

Let I be a domain of at most 2N elements. Take two
probability vectors u,w on I with atoms at most Bf.
The two can be equal or supported on disjoint lines.
Draw independent zᵢ with law ν. The probability over z
that

    D(z) = ∑_{i≠j} uᵢ wⱼ 1[zᵢ=zⱼ] > f                            (4)

is at most `N·2^−2042 + 2^(−2^31)`.

For a label a define `Uₐ=∑_{i:zᵢ=a} uᵢ` and Wₐ
likewise. Set `K₀=2^11`, `C₀=K₀ Bf` and

    D′ = ∑ₐ min(C₀,Uₐ) min(C₀,Wₐ) − ∑ᵢ uᵢ wᵢ.

This is at most D. They are equal when no output
bucket contains more than K₀ indices. For each a the
bucket count Y has `E exp(Y) ≤ exp(2Nm·(exp(1)−1)) ≤ exp(6)`
by (3). So the exception has probability at most
`N exp(6−2048) < N·2^−2042`.

By independence at distinct indices,

    E D′ ≤ E D = (1−∑ᵢ uᵢ wᵢ) ∑ₐ ν(a)² ≤ m.

Changing just zᵢ can change D′ by at most
`bᵢ=2 C₀ (uᵢ+wᵢ)`. Indeed at most two buckets change,
the diagonal term is fixed, and each capped product
changes by at most C₀ times the sum of the two mass
changes in absolute value. Therefore

    ∑ᵢ bᵢ² ≤ 16 C₀² Bf = 2^86 f³.                                 (5)

For completeness, expose the coordinates one at a time
and take the successive differences of the conditional
expectation of D′. Given the past, the next difference
has mean zero and range in an interval of length bᵢ,
since the remaining coordinates keep their common
independent law. Its conditional log moment generating
function at t ≥ 0 is at most `t² bᵢ²/8`. Indeed the
value and derivative at zero vanish, and the second
derivative is the variance under the exponentially
weighted law. Subtract the midpoint of the same
interval before bounding the variance by `bᵢ²/4`.
Integrate twice. Iteration and exponential Markov,
with `t=4r/∑ bᵢ²`, now give

    Pr[D′−E D′ ≥ r] ≤ exp(−2r²/∑ bᵢ²).

If the denominator is zero the function is constant.
Use `r=f/64`, (3) and (5). The exponent in absolute
value is at least `2^31`. This proves (4) with the
stated probability after adding the bucket exception.

We can also draw u,w from earlier independent functions.
In that case bound the probability that both atom
bounds hold **and** (4) occurs, conditioning just on
the functions defining u,w. We will not condition the
current function on a simultaneous event involving
other steps.

## 4. Simultaneous application and the menu count

### 4.1 Choosing the two input distributions

Consider one site, two different indices and one degree
at that site. The following comparisons are for fixed
functions, taking independent nonce labels.

* **Quarter.** At degree seven the two nonce labels
  agree with probability at most m. At a lower degree
  send the two independent labels through the same
  preceding unary functions. The resulting inputs
  are independent for fixed functions. Their laws
  u,w are the images in §3.1. Use §3.2 at the next
  unary function.
* **Half.** P lists different ordered pairs for different
  indices. Choose the first side on which the two pairs
  differ. The nonce labels at that quarter are independent.
  The other side uses a different quarter site and therefore
  independent nonce cells. With all functions fixed, fix
  its two resulting zeros y,y′, which can coincide.
  The two varying nonce labels remain independent.
  For degree seven, I is the union of the two lines
  with fixed side y and y′, respectively, in the required
  order. Identify a common line just once. The laws u,w
  come from the varying quarter through its seven unary
  maps followed by pairing with the specified constants.
  For a lower degree I is A. Compose each path also with
  its specified line of the half function and the earlier
  unary steps of the half. The two paths can share
  functions. Each is a deterministic function of its
  own nonce label once the maps and y,y′ are fixed.
  Their inputs to the next function are thus independent
  with the indicated laws, including when y=y′.

In each case the current function is independent of
the earlier functions defining u,w for fixed side
values. At the half pair, its entries are independent
on the union of the two lines by the full ordered
packet test. For a lower step the current degree is
absent from both preceding paths **at this row**.
The same numerical degree at a quarter is a different
function from the one at a half. These facts allow
the use of §3.2 in constructing G.

### 4.2 One event for all the comparisons

Take **every** fixed y,y′ in the half comparisons,
regardless of the chance that the two values occur.
For each comparison requiring §3, exclude a preimage
size greater than B for either of its two preceding
compositions and any output label. Also exclude
(4) together with the two atom bounds. Call the
remaining event G. Thus G involves no nonce sample,
and on G the two bounds and `D(z)≤f` hold in each
comparison.

There are fewer than `2^320` comparisons. Indeed
there are fewer than `2^37` packed places by
[the coordinate ranges](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits),
at most `256+128 < 2^9` sites per place, at most
`binom(25,2)<2^9` pairs per site, eight degrees,
and at most `N²<2^258` choices of the two constants.
The orientation was fixed by the indices. For each
comparison the two preimage estimates cost at most
`2N·2^−4095` and the remaining estimate at most
`N·2^−2042 + 2^(−2^31)`. By addition with `N<2^129`
the total exception is below `2^−1500`. This is a
union bound on the unconditioned maps. In particular
there is no multiplication of probabilities of
dependent tests.

### 4.3 First equality and counts

Fix the functions on G. For a quarter pair of indices,
if their labels ever agree, the first equality in order
from seven down to zero occurs either at the nonce label
or on two distinct unary inputs. For a half pair of
indices, if their inputs to degree seven already agree,
the differing quarter indices on the chosen side gave
equal quarter zeros. That event was already included
at a quarter. Otherwise the first equality is again
at distinct inputs. Hence it suffices to add, at
each index pair and degree, the bound for equality
on **distinct** arguments, using the independent
nonce bound at quarter degree seven.

For each fixed pair of side values, this latter
distinct-argument probability is exactly D at the
actual function, without a restriction on earlier
steps. One may drop the earlier restrictions in
this upper bound. Average back over the side values.
Thus each summand is at most f. Conditioning on
no earlier equality before applying (4) would
require another argument.

Use [Lower inputs §3.1](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs)
at the physical tip caps. The columns count indices
per owner. In the last column multiply the sum of
`binom(k,2)` over the six index counts by `8n`.

| n | Tip cap | Two half counts | Four quarter counts | cₙ |
|---:|---:|---|---|---:|
| 16 | 616 | 25, 25 | 5, 5, 5, 5 | 81920 |
| 32 | 274 | 17, 17 | 5, 4, 5, 4 | 77824 |
| 64 | 211 | 15, 15 | 4, 4, 4, 4 | 119808 |

These counts also follow by taking the square-prefix
enumeration P twice. The sum proves (1), and hence (2).
It charges every intermediate equality, including at a
half zero even though a selected half zero would not
be a hidden coordinate.

## 5. Using a first launch

Here is a version of (2) for the actual computation.
Use the destination law **before** testing `All` and
without a mask restriction. Include the player tape.
At a fixed p the addresses of Vₚ are known from
the lower table. Conditional on it, the full words
there are independent uniform, regardless of which
addresses were selected. Run the physical program
including all its internal calls in order. At p take
Lₚ to require that the first owner launch at p occurs

1. before **any** request for a Vₚ cell, public or
   internal, and
2. at one of the first 26 owner launches of its sign.

Use a marker at `7164` with the position read from
4320, before any inputs to the tip menu are requested.
Test 1 at the request, before seeing its answer.
For the purpose of testing Lₚ even a run outside
`All` uses the same syntactic marker and limit. A
failure or end before the marker supplies no launch.
One may stop the test at a finite public budget,
restrict it to earlier signs with successful returns,
and impose further conditions on the prefix determined
without Vₚ. Decide all such conditions no later than
that first marker, except for conditions known from
the other coordinates.

To verify measurability, fix all other coordinates and
change Vₚ arbitrarily. Until the first marker at p or
the first request for Vₚ, all instructions, interventions
of the player and replies coincide. This follows by
induction, including at a change of message, since the
starting state and all answers read up to that point
agree. The first of the two events, its prefix and
its ordinal within a sign are identical. In particular
one need not decide whether the new sign will succeed,
which could require Vₚ. The same proof allows any
prefix stopping test with the stipulated dependence.

Let J be the number of signs begun in a common finite
computation covering these opportunities. With one
test per distinct place, `∑ₚ 1[Lₚ] ≤ 26 J`. Indeed
each marker belongs to a single sign and a single
place. The bound holds even if additional stopping
conditions are different for different p, provided
their counted markers are all in this computation.
By (2),

    Pr[∃ p, Lₚ ∧ repeat p]
      ≤ 2^−1500 + 3115008 f E[J].                                 (6)

For the application to a kept win, use
[Signer visit §§3 and 5](Uniform2754WorkerThreeSignerVisit.md#32-hypothesis-and-one-answer).
Before a paid visit there are fewer than 26 paid
misses. Each paid visit has at most one owner launch,
and a success exits the scan. Thus 2 holds for every
owner launch in a sign that issues. The earlier internal
calls before the first launch at p cannot have used
a Vₚ cell. The calls at other positions have different
headers, and at p the lower fill is on rows 45 through
2. The earlier HT and scan packets are separated by
[Issue log §4.1](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers).
Test 1 therefore concerns a prior **public** request
on this branch. Before any owner launch at p no
signature there has been issued, so the two genuine
row-two operands are both unreleased. The service
must cover such a request even at a nonce other than
the eventual choice and even on a failed block.

The probability estimate itself is on the full law.
In particular putting `All`, the bit at p, a future
successful return or a check involving that block's
selected labels into Lₚ would invalidate the given
measurability proof. One can instead prove inclusion
of a needed event on kept wins in the larger event
on the left of (6). A separate count or prefix
comparison is required to fund the right side.
Equation (6) does not identify a physical sign with
a charged action of a simulated service.

### 5.1 Machine inputs to the launch argument

The separation used in §5 is a paper input.
`Ring.row` ranges over `Fin 2`. Its uniqueness lemma
alone cannot compare a menu packet with rows 2 through
45 of the lower fill or with HT, scan and judge calls.
Use the physical row field at bit 90 for the fill and
the packet tags for the other calls.

The marker must also precede menu entry in execution
order. In the [sign generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/generators/sign_image_2752.py#L734-L749)
the jump `0x3c00006f` at `6da4` goes to `owners`, skipping the code
at `6da8`. [The reset at `7164`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/generators/sign_image_2752.py#L886-L900)
precedes the height test and the call into the selected
tree. Only then can [the tip callback](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/generators/owner_image_2752.py#L97-L108)
enter `6da8`. This uses the generator control flow and
its correspondence to the loaded sign image.

## 6. Reproduction

From `docs/reduction` use Python 3.11 or later with
assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeNonceRisk.py
```

[The check](scripts/Uniform2754WorkerThreeNonceRisk.py)
reconstructs the six counts from the pair enumeration
at each cap and checks the rational inequalities in
§§2–4 and the coefficient of (6). In a small example
with two unequal input vectors on six indices and
three outputs of relative weights 3, 2, 1, it visits
all 729 maps. It checks the diagonal subtraction and
the exact mean of D, equality with D′ on the indicated
bucket bound and all 8748 directed single-index changes
of D′. In 99 of the maps the cap strictly reduces D.
This example checks the finite identities. The estimates
on the full maps are paper arguments.
