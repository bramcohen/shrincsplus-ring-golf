# A signed comparison at the installed key

**One extra reader step pays for the all-message deletion.**
It leaves the literal `2^−132` top of the
[installed Comparison theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPTopsAvg.lean#L156-L184)
unchanged. The extra step is in the pricing tree. The submitted
programs and the counted experiment are unchanged.

This is a paper proof for the 2,752-byte images. It gives the
joint inequality including the first inactive issue and an
explicit gap with a computable **mean**. The final physical
input is a bound on a specified subset of the remaining wins.
In particular, this argument does not prove that the verifier
reaches an active place. Sections 5–6 give the exact budget
for the remaining cases. Lean source links use `c44b2cee`.

## 1. Statement

Fix the opponent, `3 ≤ Q` and `q = Q−2 ≤ 2^127`. Write

    f = 2^−128,                 p = f²,
    β = 1 + 2^−80,              π = 17p + 4·2^−272,
    D = runDomain2752 opponent,
    K = (ρ,sk,x) drawn from avgKeys nu (original D),
    F(K) = productFail L W K,   U = usable F(K),
    ε = Pr[¬U],                 u = 1−ε.

Here π is [perAction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754FinalOuter.lean#L16-L22).
Use [the joint law](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752MaskAverage.lean#L70-L92)
with the layout and witnesses of §2. Use completeness
and the machine and address facts in the papers cited below.
In particular use the four local first-pass estimates,
the physical owner product and the priced public service
in §§2–4. The proof uses no independence after conditioning on
a win or on completeness.

Let t be any integer with

    1 ≤ t ≤ min(q,380721).

The service has **q−t** steps after an initial t steps.
All service probabilities and costs below refer to that
choice. On the joint experiment let X be the indicator of
a counted win passing the all-message test at the destination.
Let P(K) be the mean reader payment excluding the t initial
fees, with P = 1 on unusable keys. Let C be the nonnegative
credit in §4 and R the usable wins there still to be paid.
Then

    E X + E C ≤ E P + δ + Pr[R],                                  (1)
    δ = 2^−1500 + 3115008 · 2^40 f ε.

Define

    bₜ = t f u − 15 f/(16 β) − δ,
    G  = max(0, Pr[R] − E C − bₜ).

We construct `Comparison point2752` at F with counters zero,
the short and weak witnesses, and

    actual ≤ 2^−132 + β E amount,         E gap = G.               (2)

Hence for these data the literal `loss` field is **equivalent** to

    Pr[R] ≤ E C + bₜ + q π.                                       (3)

The positive part is taken only once, on a scalar after every
average. No per-ρ estimate on R is required. With t = 1,
`bₜ > f/16`. With t = 10, `bₜ > q π`, so even a remaining
charge of `q π` above the credit gives **zero gap** on this
second service. Use §5 for small q.

## 2. One experiment for the mask and the reader

### 2.1 The domain and the indexed coefficients

The [run domain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752RunDomain.lean#L34-L44)
contains the counted game footprint and
[every one-block query](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754ImagesDomain.lean#L10-L15).
Take a finite D⁺ containing D and the extra honest footprints
in [Issue log §1](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure).
Use D⁺ for the physical experiment. Only x on D enters K.
Here is a precise choice of W on D which allows the two
secret halves to vary in the input estimate.

Use the blocks J and fixed sets of
[Failure law §2.2](Uniform2754WorkerThreeFailureScope.md#22-the-arguments-of-the-lean-mask).
In terms of [classifyQuery](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752PacketClassifier.lean#L47-L100)
take the common set to consist of `.prf`, `.wotsChain` at
all four layers, `.htLeafFirst`, `.htLeafAgain` and
`.htMerkle` at layer 3, and `.pkMerge`, `.pkRepeat0`,
`.pkRepeat1`, with unrestricted remaining fields. In
particular, the chains at layers 0–2 are fixed too. Judge
offers are outside this set. For those use the actual
header of [Failure law §3](Uniform2754WorkerThreeFailureScope.md#3-placement-and-keep) with judge layer in
bits 8–11 and leaf starting at bit 12. The `.offer` argument
at this pin reads bits 12–13, so it cannot identify that
layer. Include the additional coefficient indices of
[Changing the base §3](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key).
At (ρ,sk,y) install ρ and extract the coefficient array by
index, using the high half σ of sk at the placement. In the
upper tests use the following completions.

* Keep that **indexed array**, the ordinary common upper
  cells, all higher blocks and the tested block. For the
  choice of incoming carry at an owner, keep just the common
  and higher data.
* Range over both secret halves, putting the same array at
  the corresponding positions for the new high half. Allow
  every remaining source coordinate on D⁺, including the
  scan, sibling blocks at the tested level and lower blocks.
  Normalize the owner blocks as in Failure law, then apply
  the physical change of base before execution.
* At an upper address take existence of a successful sign
  with a completed zero there. At an owner take the incoming
  carry from any launch on a successful sign, zero if none,
  and use the isolated normalized physical bit on the given
  owner block. Its failure is the absence of a finite return
  one. Intersect with the three clear projections as usual.

This specifies the [witness predicates](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FailureMask.lean#L116-L127)
themselves. The additional existential in
[field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FailureMask.lean#L76-L85)
does not change them. The retained data are functions of
the source on the fixed set, and the original source itself
satisfies the agreement test. Equivalently, two nested
choices of the unspecified entries collapse to one. In
particular, no off-D answer needs to be a coordinate in a
failure row. The range over secrets is part of this choice
of W. A predicate originally using a single fixed secret
would need a separate invariance argument to give the same
sets.

The actual key and table are allowed completions. Conversely
two reached histories at the same address have identical
higher carries even with different keys. At a group request
only the seed limbs change, and the indexed answer is fixed.
Chain, tip, join and judge replies then agree up to the
return by the induction in Changing the base §3 and
[Failure law §2.1](Uniform2754WorkerThreeFailureScope.md#21-what-is-fixed-at-an-offer).
The same argument before the block fixes the carry for a
refresh. At an owner the base permutation gives the isolated
return by [physical replay](Uniform2754WorkerThreeRebase.md#41-equality-through-the-reached-prefix).
Thus the completion rule covers actual misses, excludes
actual successes and still has a single ordered list on the
continuing path of each local row. It does not sum a tail
over possible secrets or completions.

Use [Local rows §5](Uniform2754WorkerThreeLocalRows.md#5-the-row-and-its-cover)
under its first-pass machine hypotheses for this choice.
In [FirstPasses](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752MaskRows.lean#L113-L139)
the fixed nondraw prefix and the draw replacement are still
in J. Each upper witness uses that very replacement.
The owner predicate tests the same normalized block,
including a possible infinite failure. Hence the same
short-or-stops implication applies. Use `FirstPasses.bounds`
at each supported ρ for `NuBounds`, and `law_rows` for the
joint law. In particular
[usableMass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/MomentKeyMass.lean#L73-L88)
gives ε ≤ 2^−160.

### 2.2 Conditioning for the quote, averaging for the input fees

Start with the unfiltered draws of
[Deep read §§2–3](Uniform2754WorkerThreeDeepRead.md#2-draw-the-addresses-after-the-labels).
Its smaller key consists of the higher data, indexed array,
background, high salt parts, player tape and owner status
vector. At this key neither the two secret halves nor the
hidden lower labels have been revealed to the service.
The mask of §2.1 is fixed. The indexed upper predicates need
only the higher data. The owner failures need in addition
the physical status bits, even at inactive successes.
The top argument carry uses the same indexed data and
the default over extensions.

Make a full K on this space as follows. Assemble the
**source** before moving any free word. Use normalized
owner coordinates, undoing the base placement on each
block. Put the additional coefficient entries at their
actual positions. Fill the coordinates overwritten by ρ
in x with independent uniform words. At the salt seed
positions use the high 164 bits and independent uniform
placeholders for the low 92. Put independent uniform
placeholders in x at the message addresses too. Restrict
to D. The high parts and the positions use the sampled sk.
The placeholders never enter a physical response.

Conditional on ρ and sk this x is uniform by the following
three product calculations.

1. At distinct extra coefficient positions independent
   uniform answers replace independent background. The
   installed positions have the unused original words just
   supplied. All the salt parts and message words in x have
   their product law.
2. Summing over the actual status law and the conditional
   records restores independent normalized blocks by
   [Physical menu §3](Uniform2754WorkerThreePhysicalMenu.md#3-the-law-of-one-block).
   The deep table has its product law by the successive
   placements in Deep read §2.2. At every deep bank the
   change of base is a bijection on each owner block.
3. All remaining coordinates have independent background
   law. Summing over D⁺ outside D leaves the stated product.

This proves the exact `avgKeys` law. At fixed K take the
conditional law of the auxiliary data in this construction.
This includes the player tape, prepared functions and
any needed extra answers. Add the independent fibre table
for the chosen decoder. These give a rational finite coin
law before drawing the fresh starts r, the option table H
and the reader tape d. Use the actual weights of the
finite player tape support as in
[Status §2.2](Uniform2754WorkerThreeStatus.md#22-the-exterior-and-the-remaining-product).
Embed the supports in one finite type and set defaults
off support. The product key itself has full support by
[Mask costs §6](Uniform2754WorkerThreeMaskCosts.md#6-averaging-over-installed-coefficients).

For use on the physical experiment, reconstruct message
answers from the fibre table and H. Their marginal is
uniform and they decode to H on support. Insert r into the
salt replies. On unusable keys simply take fresh uniform
message answers and starts. Move the free words on usable
keys by [the single permutation](Uniform2754WorkerThreeDeepRead.md#33-one-move-of-the-free-words).
Conditioning **for this permutation** fixes the prepared
sources but leaves the free words and d uniform. A strict
prefix determines each first assignment and no address is
assigned twice. The inverse recovers the tape in order and
then the old free words. Statuses and prescriptions persist.
Therefore the destination has the installed law, including
the original player tape. In particular with X as in §1,
[the deletion and installation](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure)
give

    actual ≤ f + β E X.                                           (4)

No invariance of `All` is used. It is tested at the destination.

The quote will be conditional on **K**. The estimates on
hidden inputs and this permutation are on their original
draws after summing out that conditioning. In general a
label, secret or free word can be determined by K. Applying
its small-atom bound conditionally on K would be incorrect.

## 3. Adding a fee without changing an actual call

### 3.1 Room on counted wins

Start with [underCap at q](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverUnderCap.lean#L16-L35),
the encoding of
[Lookup §3](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action)
and the tree of
[Launch price §2.2](Uniform2754WorkerThreeLaunchPrice.md#22-the-internal-tree).
That tree uses B = 3115008 silent ordinary asks before each
sign, at the reserved one-block query j⋆. Keep these asks.
Let N = q−t. Run this tree with N steps, retaining the sign
allowance of the q game.

On a counted win passing `All`, write A for player hash
requests, V for verifier reads and J for signs. Every sign
issues. By [the call floor](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table)
and [the issuing path count](Uniform2754WorkerThreeLaunchPrice.md#21-how-many-actions-fit) we have

    A + V + 3217187 J + 380724 ≤ Q,        J ≤ 2^40.
    A + V + (B+1) J ≤ q − 380722 − 102178 J < N.                   (5)

The last difference uses `3217187−3115009 = 102178`.
In particular J ≤ q. The cap preserves this path. This
estimate also covers every prefix ending at a sign command
before a wrong reply. All B prior asks fit there. The
capped run in a different extension need not win. For that
run the proof of Launch price only requires the cap and
the length of its common prefix.

### 3.2 A prefix of the pricing tree

Take an unframed query j† absent from the whole N-step
tree, for example a query longer than every ask in that tree
and longer than one block. There is such a
[query](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/ShrincsGolf/Oracle.lean#L24-L30).
At any bounded depth the [raw constructors](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverRaw.lean#L17-L25)
branch on finite types. One can even take a common length
over all the finitely many trees. By
[frame_eq](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Alias29ColumnMessage.lean#L39-L49)
a longer query cannot be a message frame. The internal
query lives only in this tree, outside the physical run.
It need not be sampled in D or D⁺.

Prepend t copies of `.ask j†` ignoring the reply, with the
same underlying tree after them. Respond with zero on the
first, then use the cache. Use these rules on the whole
domain of the reader.

* Take the last N words d′ of the q-word tape d as the
  suffix tape. At history length less than t use constant
  channel fields. Afterwards discard the oldest t events
  and use the suffix channel on the resulting history.
  At length j ≥ t its tape test is at j−t in d′, hence at
  j in d. Thus [Timed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverLiveTimed.lean#L42-L45)
  holds even on histories which cannot occur. There are no
  grants before the suffix. Each added ask has the same safe
  continuation for every reply, so
  [safety](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverLimitedSafe.lean#L15-L19)
  at every permitted L is preserved.
* At an ask of j† use
  [row 6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPExtMeterRates.lean#L71-L91),
  one slot, fee f, no mark, memory unchanged. This works
  also on a cache hit. Match the actual ask in the program.
  The [numeric request](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverService.lean#L30-L34)
  alone maps longer queries to a common sentinel and would
  not suffice. The
  [extended policy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPExtMeterBaseB.lean#L52-L81)
  consumes exactly the current slot, leaving the reserve
  unchanged. At every other snapshot apply the suffix policy
  after deleting those oldest t events, keeping the program
  and release map. On shorter histories use the empty list
  for that deletion. Leave a missing snapshot missing.
  Both idle conditions and all rate and incidence bounds
  hold on arbitrary inputs by the suffix conditions.
* By [hashBranch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverTrace.lean#L42-L60)
  and [cached](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverService.lean#L25-L28)
  each prefix step projects to one `.other` and adds a
  reverse-history entry. No suffix query can see one of
  those entries in a cache lookup. By
  [erun](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Alias29ColumnTabs.lean#L149-L166)
  the core and sign allowance entering the suffix are
  unchanged. Induction on the suffix steps gives exactly the
  same answers, continuations, grants and core as the N-step
  run. In this induction use d′ also for the free-word move.
  The prefix never exchanges a word.
* [Terminal replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2754TransportBottomDriverRecoveredStates.lean#L41-L50)
  recovers these observations. The first t are present
  asks even if the original tree was already done. By the
  step recursion, deleting the first t observations gives
  the suffix choices with its initial memory and zero
  reserve. The fees increase by exactly t f. Neither the
  union of marks nor the signal changes.

Fix usable K. With the conditional coins of §2.2, let T be
the sum of **suffix** fees and η the single indicator of
any mark or the digest signal. Define

    P(K) = E[T + η | K],     P′(K) = P(K) + t f.

Set P = P′ = 1 off U. By
[posted_pay_ext](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPExtMeterBound.lean#L484-L495)
and [Mask costs §3.1](Uniform2754WorkerThreeMaskCosts.md#31-an-amount-for-which-this-is-a-theorem)
the mean P′ at K is bounded by every required main or rare
price on U. The coin includes the **whole** tape d, the
driver is its padded projection and n is zero. The game,
option law, decoder and row quantifiers use q. No monotonicity
of a price or a schedule from N to q is needed.

## 4. The joint signed comparison

Take the suffix service of Deep read with the B asks per
sign. Use the higher data fixed in that paper, or a further
service satisfying the invariances of
[Deep read §4](Uniform2754WorkerThreeDeepRead.md#4-paying-the-lower-tests)
and [Launch price §3.2](Uniform2754WorkerThreeLaunchPrice.md#32-data-that-may-be-used-for-a-projection).
For any replacement require the same factorization and
destination law of §2.2. In particular any additional free
moves must preserve the mask used by the reader, its
argument carry and the choices needed for the common
prefix, including predicates on unreached addresses.
In either case require the single free-word move, the
common-prefix statements, the active issue reply, the
replay and a valid policy on this same service. No result
of an observer test is used to choose a public reply or
to stop the service. In particular all means below include
runs which lose or fail `All`.

Set all the following counts, T and η to zero off U.
Write

    m = ceil(2^64/131) / 2^185,    v = ceil(2^64/135) / 2^185,
    γ = m/(1−24m),                 γ′ = (1+2^−60)γ.

| Variable | Count or charge on the N steps |
|---|---|
| A₀ | Input hits on deep and quarter slots and on the two seed placements |
| H | Sum of m, v or f at the corresponding live tests |
| M | Middle input hits |
| Z | Live middle tests |
| D⋆ | Asks of j⋆, including repeats |
| I | Indicator of the first inactive issuing event in Launch price §3.1 |

The secret tests within A₀ include bottom seeds. Use one
test per first read, even when the high seed is shared
between two families. By
[Player path §4](Uniform2754WorkerThreePlayerPath.md#4-payment-on-the-actual-comparison)
these use the secret-independent service prefix. In
particular do not add a separate price for guessing a seed
on the real path. By
[the input observer](Uniform2754WorkerThreeDeepRead.md#41-the-input-observer)
and [the middle estimate](Uniform2754WorkerThreePhysicalMenu.md#42-middle-calls),

    E A₀ ≤ E H,                  E M ≤ γ E Z.                     (6)

Indeed at a fixed ordinary test integrate out unavailable
words and vary only the chosen input. While hidden, this
input affects neither the prefix nor the choice to test it.
Its largest atom gives the stated live fee. For the middle
slot this conditions on the record and uses the exclusion
bound with at most 24 exclusions. Sum first over the
disjoint tests at a step and then over steps. For (6) use
the conditional product at the **smaller** key of §2.2
and average. The indicators of usability are allowed there.

The first inactive issue uses the very same middle tests.
With C₀ = 119808 and B = 26 C₀, we have

    E I ≤ f E D⋆ + C₀ f E M + δ.                                 (7)

To see that the shorter suffix works here, use the projection
of [Launch price §3](Uniform2754WorkerThreeLaunchPrice.md#3-first-project-then-count)
on the destination, without fixing any of the new source
placeholders. Outside an event of mass at most `2^−1500`,
the [nonce estimate](Uniform2754WorkerThreeNonceRisk.md) costs at most C₀ f per
projected place. At an unusable extension use at most
`26 · 2^40` markers, giving the other term of δ after
multiplication by ε. At a usable extension the common prefix
from the witness reaches the B asks by (5), or encounters
a middle hit at that very place. By
[the distinct charges](Uniform2754WorkerThreeLaunchPrice.md#42-distinct-charges),
at most 26 projected places share the B asks of one sign.
Each hit used instead identifies just one place. Thus
`C₀ f` times the usable marker count is bounded by
`f D⋆ + C₀ f M`. This proves (7). None of the t prefix
asks is counted in D⋆.

Since C₀ f ≤ 2^−60, adding the full E M to (7) and using
(6) gives

    E(A₀ + M + I) ≤ E(H + γ′ Z + f D⋆) + δ.                      (8)

The increased fee γ′ together with its output test is
admissible by [Physical menu §5.1](Uniform2754WorkerThreePhysicalMenu.md#51-one-test-at-a-first-read).
The input fees in (8) use disjoint actions. Put

    S = A₀ + M + I + η,         L₀ = T − H − γ′ Z − f D⋆,
    R = {U, X = 1, S = 0},
    C = S − X·1[S > 0] + L₀ + 1[¬U]·(1−X).

The unused fee L₀ is nonnegative. It includes any additional
fees at as yet unpriced upper inputs. The first difference
in C is nonnegative since S is an integer. It keeps overlaps
and counts paid tests on losing runs. Pointwise,

    X + C = S + L₀ + 1[R] + 1[¬U].                               (9)

On a usable run this is the split at S = 0. On an unusable
run both sides are one. Take the joint mean. By (8) the
mean of `S + L₀` is at most `E(T + η) + δ`. Adding the
unusable mass gives `E P + δ`, proving (1). In particular
(1) retains just **one** output-or-signal indicator. No
estimate here scales an event down by conditioning on X.

One can keep a further credit of
`E H − E A₀ + γ′ E Z − (1+C₀ f) E M` on the left of (1)
if these means are available. It is nonnegative by (6).
We do not use it below.

## 5. The literal loss and top

Use the scalar G from §1 and take the following nonnegative
rational functions, cast at the end.

    gap(K)    = 1[U] G/u,
    amount(K) = P′(K) + gap(K).

This assignment distributes a single joint debit over usable
keys. No equality to a fixed table's conditional win probability
is required of amount. In particular it need not be at most
one on usable keys. Since u ≥ 1−2^−160 > 0, the functions are
finite and

    E gap = G,         amount − gap = P′,        E P′ = E P + t f u.

Truncated subtraction agrees here. Section 3 gives both
priced fields of
[Comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPAveraged.lean#L71-L85)
after adding gap on U. On its complement amount is one.
Apply [the common-row proof](Uniform2754WorkerThreeMaskCosts.md#4-supplying-the-literal-weak-and-short-bills)
to P′ with n = 0. In particular the choices for the weak
bill come before the mean over tapes. This supplies the
short and weak inputs of the two Comparison tops.

For the literal top combine (4) and (1). Working first in
the reals,

    actual ≤ f + β (E P + δ + Pr[R] − E C)
           = f/16 + β (E P′ + Pr[R] − E C − bₜ)
           ≤ f/16 + β (E P′ + G)
           = 2^−132 + β E amount.                                 (10)

The first equality in (10) uses
`f−f/16 = 15 f/16`. These means are finite, so the final
nonnegative inequality also holds after the extended casts.
This proves (2). Since q π is nonnegative, `G ≤ q π` iff
(3), proving the claim about the aggregate loss.

Here are numerical margins. Since `ε ≤ 2^−160`,

    δ/f ≤ 2^−1372 + 3115008 · 2^−120 < 2^−98,
    bₜ/f − (t−1+1/16) = (15/16)(1−1/β) − t ε − δ/f > 0.

For the strict sign use `1−1/β = 1/(2^80+1)` and
`t < 2^19`. Also

    q π / f ≤ (17 + 4/65536)/2 = 8.500030517578125.

Thus the following are sufficient for (3), writing
`r = Pr[R] − E C`. For the last column the construction
uses gap identically zero.

| Initial reads t | Sufficient for the loss input | Sufficient for zero gap |
|---|---|---|
| 1 | r ≤ f/16 + q π | r ≤ f/16 |
| 10 | r ≤ (9+1/16) f + q π | r ≤ q π |
| 380721 | r ≤ (380720+1/16) f + q π | r ≤ 761440 q p |

For the last entry use `q p ≤ f/2`. For q too small to
admit a chosen t use t = 1. In fact for Q < 380724 the
[key generation floor](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table)
already gives zero actual win probability on every table,
independently of `All`. Counts and R must always be for
the chosen N. Changing t and retaining the old probabilities
of adaptive events would need another argument.

With (3) and their numerical receipts one may now use
[Comparison_avg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPTopsAvg.lean#L156-L184)
or [ComparisonTrue_avg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPTopsAvg.lean#L212-L243).
The same comparison, n, loss and top are available for
[underAverage_avg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPTopsAvg.lean#L52-L69)
at this point, with its own inputs. In particular no change
to `mixed_horizon` is necessary. For
[Cells_avg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c44b2cee020c808b955a0b6d4371afe43b3c990e/src/Uniform2752FinalPTopsAvg.lean#L110-L124)
(10) and the loss bound give the bridge at pay P′. Its
separate `splitRisk` input is not obtained here. For the
Records tops a prescribed `gapOf` or a debit from
`EnvironmentP.retry` cannot simply be replaced by our gap.
Those routes still need the records tests of
[Mask costs §5](Uniform2754WorkerThreeMaskCosts.md#5-what-a-literal-environment-costs).

## 6. Which wins remain

There is a useful sufficient form of (3) for an upper
identification proof. It specifies events even when the
proof of their price is still missing.

On R, work through original actions in order. Separate
the following cases, stopping at the first applicable one.

1. **Higher input or disagreement.** A named additional
   input test hits on the common prefix, or the serviced
   prefix first loses agreement. Compare through the
   verification suffix too. On the prefix before either
   event, Deep read gives equality of the lower and seed
   answers and the framed answers are shared. Its
   [active issue proof](Uniform2754WorkerThreeDeepRead.md#52-agreement-including-before-a-later-failed-sign)
   supplies the sign payload given the necessary higher
   data. A first inactive issuing command on this prefix
   would give I by (5) and Launch price §3.1, contrary to
   S = 0. Thus with those service premises only a higher
   input or missing higher agreement needs a charge here.
   With the fully fixed higher data and background answers
   of Deep read there are no additional input tests. Its
   active issue and ordinary reply rules then exclude this
   first case outright. That version still needs cases 2–3.
2. **Higher identification or activity.** At the successful
   verifier require the actual opposite top operand for
   the argument check, clear upper addresses, an active
   owner at the submitted place and its accepted HT0 word
   at the same carry. Take failure of any of these facts.
   An active place here means a physical one without
   examined repeats. Activity of earlier issues alone
   does not establish this.
3. **Signed upper fields.** In the signed case require
   the upper marks, nonces and ordered operands needed for
   equality with the issued buffer. Take failure of this
   requirement.

These cases cover R. Otherwise
[Deep read §6](Uniform2754WorkerThreeDeepRead.md#6-consequence-for-verification)
gives the digest event and the necessary lower fields.
The owner one and upper clearance give the fourth clear
address. The verifier's framed read is in the common
prefix by (5). By
[the terminal implication](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication)
the buffer is in the real log or the signal is true.
The former contradicts a counted win, the latter η = 0.

For example, under the free-cell and prescription hypotheses
of [Reader links §§3–5](Uniform2754WorkerThreeReaderLinks.md#3-forward-links-and-a-sufficient-balance),
include the forward two- and three-stage marks in η, with
no competing fee on their slots. The backward orders cost
at most `5 N p` and coincidence with a prescribed intermediate
at most `N p`, also when restricted to R. Those estimates
use first reads in the suffix, including earlier requests
before verification. For N = 0 both events are empty.
Let L be their union and write
R₀ for the union of cases 1–3 on R outside L. Then

    E gap ≤ max(0, Pr[R₀] − E C + 6 N p − bₜ).                    (11)

In particular, for any of the permitted t, the sufficient
input

    Pr[R₀] ≤ E C + q (11p + 4·2^−272)                             (12)

gives `E gap ≤ q π`. For t ≥ 10 it gives zero gap. If one
bounds case 1 with additional fees from L₀, debit those
fees from C in the estimate of the other cases. Equivalently
put the entire union on the left of (12) and the credit on
the right just once. The estimate can also be used without
the linked-path hypotheses by taking L empty and using (3)
directly on all three cases.

Equations (1), (2) and (11) isolate the remaining physical
work. No verification activity bound, identification of
the upper records or bound (12) is asserted here. The
numerical receipts of the chosen top are independent
inputs as well.

## 7. Reproduction

Run [the companion check](scripts/Uniform2754WorkerThreeJointLoss.py)
with Python 3.11 or later from a checkout containing the
pinned revision. It uses exact rationals for the constants
and finite examples for the prefix, the two laws and the
signed payment. It compares 60000 cached and uncached
histories with their padded versions, verifies 290 instances
of (9), tests 924 joint debits and enumerates 1536 atoms
for each law in the small model. It does not execute the signer or build Lean.
