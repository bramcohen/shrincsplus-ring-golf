# Input fees and output tests for unframed requests

Paper proof for the 2,752-byte reduction at K = 5713.
Lean references are to
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Lookup](Uniform2754WorkerThreeLookup.md) for the
internal reader and
[Local reads](Uniform2754WorkerThreeLocalRead.md)
for the application on active owner blocks.

## 1. Statement

The posted estimate allows a different **input fee**
and **output test** at every unframed request. Let

    f = 2^−128,
    c = (256/131 + 2^−51) f.

Given the entire pre-step observation s, let g(s) be the
fee and let H(s,z) be the test on the current 256-bit
tape word z. Write h(s) for its probability on a single
uniform word. The only numerical conditions are

    0 ≤ g(s) ≤ f,             g(s) + h(s) ≤ c.                    (1)

Use zero fee and the constantly false test on anything
other than an unframed ask. In particular signs, framed
queries and missing observations are free of these two
charges. An unframed ask means `frame j = none`. It can
be at **any** address, including one outside the local
packet set. One can give zero fee or a false test on a
cache hit, or use (1) there as well.

Fix g and H **before** drawing the tape, the starts and
the option table. They can depend on the other fixed
parameters of the reader estimate, and then on s alone
for g, and on s,z for H. In particular they cannot
consult future words through an extra argument. They
are observers of the serviced path. They need not
be supplied to the tree or to the channel.

In [`Meter.posted_pay`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L81-L91),
replace the reward by

    fee = ∑ j<q, g(sⱼ),
    hit ↔ ∃ j<q, H(sⱼ,d(j)).                                      (2)

The same conclusion holds, with the original right
side and no change to the player. The observation
when evaluating the reward is reconstructed from the
terminal core as in §2. The hypotheses on the tree,
the channel family, the game and the digest law are
unchanged. This is a generalization on paper. The
existing [`Gauge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L15-L24)
only predicts a single full label and rules out
predictions off the packet set.

Two useful cases are a 128-bit input test together
with a guard output, and a truncated owner match
as one output test. The former needs the actual guard
modulus 135. The latter needs no split into two lifts
in the proof of service agreement.

## 2. Objects in the estimate

Use the notation of
[`Meter`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L2-L51).
Keep the fixed coordinate vector, formerly `J.x`.
No prediction function is needed. The step argument
s is a `Snapshot`, an option of a
[run state](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L67-L71)
including the raw command, reverse history and release
flags. A missing element in a list gives `none`.
All types are the reader's internal types if the
Lookup encoding is used.

For each tape d and channel V(d), use
[`revised`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L41-L47)
with the fixed coordinate vector and this channel.
At a terminal core it reconstructs the q observations
using the digest and signing maps there. Make a
[`Reader.Reward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverVisible.lean#L41-L55)
by (2) on these observations, with nonnegative casts
for the fees. Its readout charges the sum plus the
indicator of the **union** of hit and signal.
The fee and hit fields are evaluated on the core
with `otherBad` set to false, which has identical
digest and signing maps as in Lookup §5.

Here is the precise claim. For a raw Boolean tree P
safe at L and a family of channels V on tapes of
length q with [`Timed V 0`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L40-L47),
let A(d) be the player projected from P using V(d)
at empty history and empty release, and let R(d)
be this reward. For a game G with `G.oth = pure false`,
take dd with the same distribution as
`accDist (config G)`. For every price row w,

    E_d Reader.tables G dd (A(d)) q L (R(d))
        ≤ E_d Reader.posted G A q L w d.                          (3)

Here d is fair, with independent
[`singleDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveResample.lean#L22-L26)
words. All sums of fees below are nonnegative, so
we give ordinary rational identities inside the
casts. State averages and inequalities can be read
with the casts of [`avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverVisible.lean#L15-L36).

## 3. The one-step inequality

Fix both lists for the
[`FixedLists`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLists.lean#L18-L23)
calculation and let C be their concatenation. Set
X to [`price G C`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29External.lean#L42-L51).
Then `f ≤ X ≤ 1` and `c ≤ X`. Indeed
[`floorQ`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Windows93.lean#L12-L15) is f, and
[`Alt131.c`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alt131.lean#L100-L107)
is exactly c using [`A = 131`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alt131.lean#L12-L16).
These agree with [the menu constants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L92-L98).

With n steps remaining define

    tₙ = (1−(X−f))^n,
    aₙ = f n + 1 − tₙ,               bₙ = f n + 1.

Thus `0 ≤ tₙ ≤ 1`. These are the unused weight,
[allowance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnStopped.lean#L12-L17) and full cost.
Use the [reserve](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveReserve.lean#L38-L54)
equal to bₙ if a hit has already occurred or
`seenMain G.covered C` holds in the current state,
and aₙ otherwise.

At a fixed unframed step with n further steps, the
other transition leaves the digest state unchanged by
[`silent`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnHiddenCarry.lean#L35-L39).
When the current reserve uses the higher branch it
suffices to check `g(s)+bₙ ≤ bₙ₊₁`, which follows
from g(s) ≤ f. If the current reserve uses the lower
branch it suffices to check

    g(s) + aₙ + tₙ h(s) ≤ aₙ₊₁.                                  (4)

The right side minus the left is exactly

    (1−tₙ) (f−g(s)) + tₙ (X−g(s)−h(s)) ≥ 0,

by (1). This is the two-endpoint proof behind
[`local_add`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveReserve.lean#L62-L85).
Both endpoint inequalities matter. A bound on
g(s)+h(s) alone would leave the higher branch open.

While the next command can depend on z, the continuation
bound uses only the new reserve. Its possible increase
over aₙ in the lower branch is tₙ times the hit
indicator on **that same z**. This gives (4) without
any independence assumption on the next command and
the hit.

## 4. Prefix induction

Work with a general suffix of the reader game and an
arbitrary raw command, reverse history es, release flags,
initial state, remaining sign allowance and Boolean
assertion past. The channel family on the suffix
tape must satisfy `Timed V es.length`. For the resulting
list of pre-step states l and terminal state y use the
payoff

    (∑ j<n, g(l[j]?)) +
    1[past ∨ (∃ j<n, H(l[j]?,d(j))) ∨ seenMain G.covered C y].

Only the first summand is summed over j. The missing
entries, denoted by optional indexing, have zero fee and
no test. Average under
[`path`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLivePath.lean#L23-L28)
and the independent fair suffix tape. We claim the
result is at most the reserve of §3 with n steps.
This is the assertion [`Bounded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterMove.lean#L78-L82)
with the new payoff.

For n zero or a stopped path there are no observations,
and the only possible charge is the indicator of past
or the initial `seenMain`. This is at most the reserve
in both branches. A done and a sign with zero remaining
signs have exactly these stopped paths by
[the base cases](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBound.lean#L90-L131).

For the induction at length n+1 let s be the current
observation. Split the tape into a first word z and a
suffix. Prepending s adds g(s) and changes past to
`past ∨ H(s,z)`. This is the finite sum and finite
existence split of
[`final_front`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L70-L92).
One can now average the first word and transition
before the remaining tape, as in
[`expose`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L93-L127).
In detail the path equations below hold for each
whole tape. By timing at index zero the fields used
at es equal those obtained using the first word with
zero suffix. Thus the next command and the one event
prepended to es are fixed given z and the result of
the current transition. The channel family on the
suffix is timed at the new length by
[`tail_timed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L59-L66).
Commute the finite suffix mean with the current
transition, and apply the induction hypothesis there.
This argument permits a different next command for
each transition result and each first word.

There are three branches.

1. On an unframed ask use
   [`path_other`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLivePath.lean#L46-L54).
   The transition of the digest state is silent. The
   old cache can supply the answer, or the channel
   can use z. In either case §3 bounds the new charge
   and mean continuation reserve by the current reserve.
2. On a framed ask use
   [`path_hash`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLivePath.lean#L29-L44).
   Here g vanishes and past is unchanged. For each z
   apply [`digest_move`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveMove.lean#L46-L66)
   to the `hqStep` distribution. When the initial
   state is unseen, the required bound on expected
   `phi` is exactly the one from
   [`hash_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterMove.lean#L119-L132),
   using the third inequality of `rates`. Thus the
   mean continuation reserve is at most the current
   reserve. This includes a framed ask with a cached
   answer, which still makes the digest transition.
3. On a processed sign use
   [`path_sign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLivePath.lean#L56-L72).
   Again g vanishes and past is unchanged. Apply the
   same `digest_move` at the `signStep` distribution.
   The new command uses the returned ticket and the
   new release set, with one fewer available sign.
   At an unseen initial state the bound on expected
   `phi` follows from `signStep_phi_le` and `unseen`
   as in [`issue_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBound.lean#L50-L63).

This completes the induction. In the last two branches
only the vanishing fee and test on the current state
were used. Their proofs do not need a classification
of **other** addresses as inside or outside a packet
family. In the first branch only (1) was used on s.

### 4.1 From the prefix estimate to the posted estimate

Start at `initSt b e` for the two fixed lists, with
past false, empty history and no releases. The initial
state is unseen. The mean is at most a_q by the lower
branch of the reserve. Since P is safe, at every
terminal state the optional indices of its replayed
list are exactly the observations of `revised`. Use
`public_prefix` and `states_eq` in
[`active_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L47-L66).
This identifies the payoff with `Reader.active` for
the reward (2). The proof compares the fee and test
at identical observations. It uses no special property
of a single-label predictor. The replay on the core
with `otherBad` reset is the same as in §2.

This proves `FixedLists` for every pair of lists of
the required lengths. Apply
[`averaged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLists.lean#L63-L81)
with the given option law to get (3). The right side
is still the expected [posted price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLists.lean#L45-L56).
In particular its cast to the P comparison is unchanged
as in Local reads §6.

## 5. Exact rates

For a uniform 256-bit answer define

    μ(ρ,b) = ceil(2^64/ρ) / 2^(64+b),
    m = μ(131,121),       v = μ(135,121),       γ = m / (1−24m).

The probability of a fixed low b-bit pattern and a
fixed residue of the third limb modulo ρ is at most
μ(ρ,b) when `b ≤ 128`. The b bits are independent of
that limb. The high limb and the other low bits are
unrestricted. For a fixed 128-bit word alone the
probability of matching the low 128 bits is f.

Thus the [ordinary label](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L100-L110)
has maximum mass m, an
[owner truncation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportPay.lean#L11-L24)
has maximum mass 2m, and the
[guard](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L40-L47)
has maximum mass v. In the table g is an available
fee. The last column is an **upper bound** on the
incidence of the output test. At one request take just
one row. Each row satisfies (1).

| Intended step | g | Bound on h |
|---|---:|---:|
| Middle input with excluded labels | γ | m |
| Quarter with ordinary child | m | m |
| Truncated owner-root output | 0 | 2m |
| Ordinary deep step | m | m |
| Row 45 degree 33, guard input | v | m |
| Row 45 degree 34, 128-bit input | f | v |
| One secret address test and no output test | f | 0 |
| Two bounds with up to 24 exclusions each | γ | γ |

The first line uses γ because
[`Action.step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverJoint.lean#L11-L27)
has that fee. The output test in the third line compares
a single truncated label, so both lifts are covered.
It replaces both the mark and the separate unit-fee
charge in Local reads §4 for **that** request.
It cannot be used to charge any further input there.

At row 45 the degree is that of the **output**. The
request producing 34 uses the low 128 bits of the seed
reply and returns a guard label. The request producing
33 consumes that guard label and returns an ordinary
label, by [`terminal` and `down`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L53-L64).
Here the exact margin is

    (c − f − v)/f = 114224630549020047 / 18879089637937119232 > 0.

Replacing v by m in this row would fail since f+m > c.
For the remaining inequalities use
[`exact_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754Menu.lean#L92-L98)
and `0 < v < m ≤ γ`, including `2γ ≤ c`.

### 5.1 Reproduction

From the repository root, using Python 3.11 or later,

    python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeReaderFees.py

[The check](scripts/Uniform2754WorkerThreeReaderFees.py)
counts each residue fibre for the three projections
and checks both endpoint inequalities on all eight
rows by integer and rational arithmetic. It also checks
the strict failure with m in place of v. The two
endpoints suffice for all lengths by (4).

## 6. What remains to apply (3)

Equation (3) pays for an input event only through a
separate estimate of its probability against the mean
of the fees. For example, averaging over a hidden label
with all other data fixed requires the choice of its
guessed value to be stable while that label is hidden.
The size of an unconditional fibre alone does not give
this. For an output test the marked word must be the
word used in the implication under proof, for example
by the adaptive placement of
[Replay law §6](Uniform2754WorkerThreeReplayLaw.md#6-a-fresh-public-word-at-a-previously-unexamined-packet).

Both steps must use exactly the service and history
of (2). In the application a first matching secret
address is charged by an input estimate. It is not
detected by a test on the reply. A good owner offer
already examined by a signer, including a visit which
never returns successfully, likewise does not in
general use a fresh tape word. No conclusion on that
case follows merely from the output rates in §5.
