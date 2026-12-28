# From the extended reader to the 2,752-byte security statement

**Four initial reads suffice with zero gap and zero additive loss
at the top.** They can use the same one-block address as the
pre-sign reads, even when the player also asks there. We give
the tree, policy, channel, coin law and counter for the
[installed Comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPAveraged.lean#L65-L85) and use the actual counted probability
as the argument of [security_of_leaf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752Leaf221Glue.lean#L38-L70).

This is a conditional paper proof. It uses the honest completeness
field, the local image arguments of §§1–2 and 5, the further
obligations in §1.5 and the three numerical inputs of §6.
The local image and numerical premises still need proof.
The original source links use `32dcc5c6`. At `c32b017aa`
the [reader interface](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L76-L101) and
[the checked-page theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImagesRootCost.lean#L29-L41)
give the implication with the literal machine probability.

## 1. One counted run

Use s = [images2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Images2752.lean#L9-L16), pg = [machinePrograms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnContest.lean#L46-L64) s. For every opponent
a and natural Q put

    win a Q = Pr[won = true ∧ calls ≤ Q | s.securityExperiment a].

We prove [s.Security](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/ShrincsGolf/Statements.lean#L53-L58) from the inputs above. Give
`security_of_leaf` this very function. The link is reflexivity.
By [machine_game](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnContest.lean#L103-L115) the same probability uses
`experiment pg a` with its whole counter. No player query,
discarded signing work or verifier call has been removed.

### 1.1 Below the first parent

Use [the two image prefixes](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table) on every table, including an
unfinished run. In particular the keygen floor is required
even on tables where keygen aborts. The group calls are
34·13+5. The 412 leaves
each cost 41+21·42 chain calls. One more call makes the first
parent. Splitting the prefixes there counts individual calls.
The total number of compression blocks alone would give
only an upper bound on calls. Both key generation and every
signing input therefore cost at least

    447 + 412·923 + 1 = 380724.

Use [security_below_keygen_of](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnContest.lean#L584-L604) with this K. Thus `win a Q = 0`
for **every** Q < 380724. This gives the `floor` field directly
(or use [floor_of_calls](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FloorBridge.lean#L73-L87) with the weakened bound 3).
It also gives the `leaf` field below 380724 by nonnegativity.
Here `floor` and `leaf` are the [probability bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752Leaf221Glue.lean#L46-L56)
for 1 ≤ Q < 3 and for 3 ≤ Q with Q−2 ≤ 2^127 respectively.
The [floor and low fields of Valid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L39-L44)
in Issue log §3 are call counts on a table. They follow
by weakening the two 380724 bounds to three and one.
The [small-budget split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L116-L134)
needs only the keygen count.

For the rest take

    380724 ≤ Q,      q = Q−2 ≤ 2^127,      N = q−4,
    f = 2^−128,      β = 1 + 2^−80,        Π = point2752.

In particular q ≥ 4. The only other range of Q is already
covered by probability at most one in `security_of_leaf`.

### 1.2 What we keep

Take [the run domain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752RunDomain.lean#L32-L44) D. It includes [every one-block query](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754ImagesDomain.lean#L10-L15).
Take a finite D⁺ containing D. The inclusion supplies
[hDm](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L77-L83). Require each of its four families of
address blocks to contain the 2^256 ordered judge packets
at every address, including disabled ones. This follows
already from D. Each [judge packet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752OfferClass.lean#L43-L68)
is a one-block query. Its header selects the block by
§2.1 below and its four payload words recover the two
ordered arguments by [Local rows §1](Uniform2754WorkerThreeLocalRows.md#1-split-off-a-single-draw-table). Their index is the
first 128-bit argument plus 2^128 times the second.
Take the complement in that block as the other summand of
[DrawSplit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752MaskRows.lean#L42-L51). This supplies the split used in
[UpperFacts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752MaskFirstFacts.lean#L43-L52) and
[OwnerFacts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752MaskFirstFacts.lean#L70-L77).

Enlarge D⁺ further to contain the honest footprints at
all sk in [the deletion lemma](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure) and every query in
the compiled capped trees down to depth q, over the finite
coins and keys below. For fixed tree and depth the latter
union is finite by induction on depth, since both answer
types are finite. Keep these two inclusions in the proof
of `top`. They are local requirements of that proof.
The reader record has no separate fields for them.
Use `extend D⁺ ∅` on an assignment there.

Apply [eager](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754FinalGame21.lean#L16-L56) with programs pg to the whole game on D⁺. Use
[withCoins](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnCoins.lean#L15-L73) with a common upper bound over sk on the coin
indices of its counted computation. This gives the
[finite tape law](Uniform2754WorkerThreeStatus.md#22-the-exterior-and-the-remaining-product) for tp. The same tp is used in compilation.
The cap will be imposed only after this step. On any table
let All mean honest success for every message at the sampled
secret. By [Completeness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/ShrincsGolf/Statements.lean#L21-L24) and [the eager honest identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/HonestOracleEager.lean#L40-L51) the
mass of ¬All is at most f **before** coefficient installation,
at each sk. Split the counted win into its part on All and a
part of mass at most f. Apply [transferAtKey](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MachineTransfer.lean#L115-L126) to the first
part only, with domain D⁺ as in [the deletion lemma](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure). In the ideal term of
[idealEqTrial](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MachineTransfer.lean#L134-L153) return a loss on ¬All and otherwise run the
counted game at this sk. Write X for the indicator of All
and a counted win in the installed experiment. We have

    win a Q ≤ f + β E X.                                          (1)

Here the ideal term first installs the raw coefficient
replies. The physical change of variables in §2 will realize
that very law. The player coins remain unconditioned.
No success, failure, compression or cycle test has to survive
the change of variables. Test All and the counted win at its
destination. [The honest fields argument](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure) obtains completeness
from the honest inputs alone when this implication is used
for the certificate. We use §1 of Issue log for this
deletion. Its [§2](Uniform2754WorkerThreeIssueLog.md#2-passing-2-to-the-p-comparison) gives an alternative arithmetic
finish. Here §5.3 absorbs the loss using four initial reads.

### 1.3 Room through the verifier

On X = 1 key generation returns a public key. Every sign
issues. This follows by evaluating the same hash-only programs
on the common table in All. Use [under_exact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverUnderExact.lean#L15-L39) with the two
floors of §1.1. On the capped play the count and win persist.
Let Aₕ be its player asks, J its signs and V its verifier
asks. By [the successful visit argument](Uniform2754WorkerThreeSignerVisit.md#5-closing-the-induction-and-identifying-the-issue) and
[the issuing count](Uniform2754WorkerThreeLaunchPrice.md#21-how-many-actions-fit) each sign costs at least

    380724 + 2·512·21·53 + 992·22·42 + 780143 = 3217187.

The first term includes the short HT3 column. The next two
count every full HT2, HT0 and HT1 chain of the issuing visit.
The last counts its lower fill before the owner call.
These intervals are disjoint, including when a message or
place was seen before. Other visits only add cost.

Put C₀ = 119808 and B = 26 C₀ = 3115008. [Compilation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverRaw.lean#L28-L59) runs
the final check in the same tree, appending each actual
option to the signing log. By its evaluation and
[the event count](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table),

    Aₕ + V + 3217187 J + 380724 ≤ Q,      J ≤ 2^40,
    Aₕ + V + (B+1) J ≤ q − 380722 − 102178 J < N.                 (2)

Thus the N-step suffix has room through the final result,
including B extra asks before each sign. Every prefix up
to such a command has this room, even before its reply is
known to match. We impose (2) only on the witness win when
comparing a second extension in §5.


### 1.4 Where execution hypotheses enter

For all relevant calls require the actual packet classifications
in §§2.1–2.2. In particular the indexed coefficient, chain, HT3
and key calls must be in the common class, and the lower
tips, joins, judge draws and owner packets must be in their
stated blocks. The layout by itself only partitions queries.

We use two kinds of image arguments. For a reached paid
interval take [the live prefixes](Uniform2754WorkerThreeSignerVisit.md#41-what-a-tree-may-change) through all [HT calls](Uniform2754WorkerThreeSignerVisit.md#42-top-path-and-the-three-lower-ht-calls)
and [owner calls](Uniform2754WorkerThreeSignerVisit.md#43-ring-and-owner). At a miss the saved link and scan state
give [the next visit](Uniform2754WorkerThreeSignerVisit.md#51-miss-and-retry). Apply [the list induction](Uniform2754WorkerThreeSignerVisit.md#62-induction-over-the-list) across
the entire log, so an earlier zero and a repeated message
are both included. Selection is used to identify returned
pointers only **after** a one. At a counted win apply
[the arbitrary byte result](Uniform2754WorkerThreeBytes.md#1-two-statements-to-use-in-descent), [the lower verification trace](Uniform2754WorkerThreeRingTrace.md#1-statement)
and [the upper verification trace](Uniform2754WorkerThreeUpperTrace.md#1-statement) to the supplied bytes
and the actual final successful exit. The only required
agreement with the issued fields is proved in §5, after
identifying the place and the inputs in that trace.

For the other use, a first pass at a fixed address in
§2.2, the table is arbitrary. It might never lead to a
counted game or even to a completed call. There we need
only local steps from the specified initial data. In
particular no probability estimate about the signer is
an input to the local failure bounds.

### 1.5 Other proof obligations

Here are the additional steps between the local image results
and the numerical tests. All refer to the **same** installed
experiment. The cited arguments are needed even with complete
instruction traces.

* The [joint sampling proof](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation) gives the product source, the
  conditional coin law for the quote and the installed
  destination, with the same mask on both sides. Use the
  full version before restriction as in §2.2.
* [ExtPolicy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L47-L67) requires incidence for **every** pre-step
  observation. Use §4.1 with [the lower tests](Uniform2754WorkerThreeDeepRead.md#42-output-tests-on-the-same-steps) and
  [the upper targets](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions), including the linked slot guard.
* The tables in [posted_pay_ext](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBound.lean#L484-L495) must pay exactly the mean of
  `4 f + T + η` at each usable key after averaging the reader
  coins. Use [terminal replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverRecoveredStates.lean#L41-L50) and [rewardExt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L97-L105) as in §4.2.
* For §5.2 use the following five estimates under the
  unfiltered joint law, with suffix terms zero off U.

| Estimate | Paper argument |
|---|---|
| E A₀ ≤ E H₀ | [the live tests](Uniform2754WorkerThreeIssuedLeaves.md#6-the-credits-and-the-two-averages) and [the player reads of seeds](Uniform2754WorkerThreePlayerPath.md#4-payment-on-the-actual-comparison) |
| E M ≤ γ E Z | [the live tests](Uniform2754WorkerThreeIssuedLeaves.md#6-the-credits-and-the-two-averages) at the selected middle place |
| E A ≤ E H | [the hidden upper law](Uniform2754WorkerThreeUpperLaw.md#62-prices) at the chain steps |
| E I ≤ f E D⋆ + C₀ f E M + δ | [the projected marker argument](Uniform2754WorkerThreeLaunchPrice.md#4-transfer-to-the-serviced-path) and [its transfer after the upper openings](Uniform2754WorkerThreeIssuedLeaves.md#34-the-comparison-before-a-first-inactive-issue) |
| E Bₗ ≤ 6 N f² | [the linked bound](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions) in the N-step suffix |

## 2. Concrete inputs to the installed law

Use [L2752, W2752 and law2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPTops2752.lean#L43-L72) with their finite-set
argument equal to **D⁺**, the very argument to
`transferAtKey` in §1.2. Take [the original draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnReseed.lean#L14-L19) on D⁺,
so that

    K = (ρ,sk,x) ∼ keys = avgKeys nu (original D⁺),
    fail = productFail (L2752 D⁺) (W2752 Ut Us Ub Uo),
    U = usable (fail K),   ε = Pr[¬U],   u = 1−ε.

Use [layoutDeep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskOwnerWitness.lean#L129-L139) D⁺ at every sk. For a one-block query j,
`Bank.included` gives j ∈ book ⊆ D ⊆ D⁺. In particular
[the coefficient requests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754ImagesPhysical.lean#L15-L21) give the cover for
[installation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754ImagesFill.lean#L11-L28) at every seed on D⁺. Conversely a coordinate
in D⁺ outside D has positive first component, so
[the classifier](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752PacketClassifier.lean#L95-L99) gives only `.framed` or `.other`.
The mask rows still use their full one-block sets.
The layout's fixed class has the indexed
coefficient inputs, every upper chain, HT3 and the key calls
by [inG](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskClasses.lean#L144-L156). Use [the physical placements](Uniform2754WorkerThreeDeepRead.md#21-the-independent-sources), including the extra
indexed entries. Work at the installed table of ρ,sk and the
normalized owner blocks of x. The physical and normalized
tables differ by the switch at each owner. This convention
matters for both the witnesses and the public replies.

### 2.1 Four rows on the entire domain

Here is a choice for the [upper row fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskUpperWitness.lean#L46-L60). On each of the
three rows use the finite input data e and enablement of
[the successful records](Uniform2754WorkerThreeUpperLaw.md#31-blocks-and-inputs). E can be a tagged union over
addresses on that row with a disabled element. Use that
element for e whenever disabled. For `zeros a` take the **set**
of pairs of e and the entire current block at a completed
zero return of this call in any successful sign, allowing
earlier paid visits. Use the same class of signs as in
[the witness definition](Uniform2754WorkerThreeUpperLaw.md#41-definition-on-arbitrary-tables). A refusal inside a call does
not suffice. There is no global sign-success test on x.

At fixed ρ,sk, agreement on the common class fixes the
indexed answers, chain inverse and HT3 selection. Agreement
also on a whole higher block preserves the record there
by [the local comparison and partition](Uniform2754WorkerThreeUpperLaw.md#32-which-records-to-use). Descend from HT2
to HT0. These statements give `enabled_hi` and `e_hi`
for Ut, Us and Ub, since [the three higher sets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskUpperWitness.lean#L92-L105) contain
exactly the shared data and the required earlier rows.

For [the owner row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskOwnerWitness.lean#L147-L160) use T containing the address and
incoming carry, with zero carry when unavailable. Let N₀
be the disjoint union of normalized blocks indexed by
address. Supply `nb` by restriction to the indicated
block and `exitOne` by the isolated zero-base search
reaching its first exit at one in finite time. Return
false on mismatched tags. The same induction through HT0
gives `t_hi`. The block is contained in the owner's fixed
set, giving `nb_F`. For physical replay this fixed set
also contains the [deep inputs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskOwnerWitness.lean#L85-L96) giving the bank for the
switch at this very address. This is the normalized bit
of [the owner comparison](Uniform2754WorkerThreeRebase.md#42-compatible-physical-bits), including nontermination as
failure before the additional clearance test.

For clarity about membership, write p = a₀+512(a₁+
1024(a₂+512a₃)). Use the mix of lengths and place ranges
of [the physical layout](Uniform2754WorkerThreeUpperLaw.md#31-blocks-and-inputs). The three tree numbers for
HT2 through HT0 and their respective judges have the
following common addresses.

| Search | Number | Judge | Address |
|---|---:|---|---|
| HT2 | a₃ | (3,a₃,0) | top a₃ |
| HT1 | a₂+512a₃ | (2,a₂,a₃) | suffix (a₂,a₃) |
| HT0 | a₁+1024(a₂+512a₃) | (1,a₁,a₂+512a₃) | branch (a₁,a₂,a₃) |
| Owner | p | (0,a₀,p/512) | leaf p |

The entries are natural integers, with quotient by 512
rounded down. Substitute the numbers into [treeAddr](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskLayout.lean#L108-L121) and
the ordered triple (layer, leaf, parent) into [offerOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752OfferClass.lean#L46-L58) and
[judgeAddr](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752OfferClass.lean#L97-L108). For the owner use [judgeAddr2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskClasses.lean#L174-L177), which
reduces the leaf field modulo 512, and use [placeOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskClasses.lean#L124-L142) on
the corresponding ring and owner forms, including every
unary. Judge layer comes from bits 8–11. The stored leaf
begins at bit 12. The `.offer` argument of [classifyWords](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752PacketClassifier.lean#L66-L99)
alone does not implement this decoding. Thus the judge
answers for one search belong to that same block.
No restriction to an actually reached address entered
these definitions.

For [RowsPremise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L55-L74) take the record of
[Upper law §5.1](Uniform2754WorkerThreeUpperLaw.md#51-one-exposed-sigma-algebra) with domain D⁺. At **every**
ρ, sk and y on D⁺ the four evaluated decisions are the
fixed predicates bt, bs, bb and bo at the corresponding
address and `rec (ρ,(sk,y))`. The joint draw of §2.2 has
first marginal keys. On its support `rec K = keep B`,
where B here is the exposed record of Upper law, distinct
from the padding count in (2). The first assertion is a
factorization on the entire domain. Only the equality to
the sampled record uses support. Use the exposed record
of that section on the very draw used in the upper
estimate. Equal exposed records give equal masks and
equal usability even across distinct keys. The abstract
`rows` field alone does not specify which data are exposed.

### 2.2 First passes and the source law

For [ft, fs, fb and fo](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L84-L88) use the local
arguments for every ρ, sk, address and ordinary argument.
For fp at a supported ρ take [the FirstPasses fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskRows.lean#L113-L139).
Split off the 2^256 ordered judge packets at the given
address. The complement includes all nondraw inputs in
that block. In [one FirstPass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752MaskRows.lean#L57-L77) at a disabled upper
address take `short` constantly false, the first m₀ indices
in numerical order for m₀ offers and carry zero. The
embedding exists since m₀ < 2^256. The loss is zero and
`first` is vacuous. In every other case, with higher
data fixed, use the short event, list of pairs and carry of [the four local bounds](Uniform2754WorkerThreeLocalRows.md) with
[the screened callback](Uniform2754WorkerThreeUpperInputs.md#52-the-screen-and-count) for [judgeAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752Judge.lean#L24-L36). The local image
premises here are the initialization and individual frame
transitions listed at the start of that proof. These
include the store and resume rules, callback return and
the isolated owner without an external timeout. They
are required on arbitrary local tables. The induction
through a finite first pass there needs no total running
time bound on the search.

To see the scope of these steps, initialize a separate
frame by [the register setup](Uniform2754WorkerThreeSelection.md#2-layout-and-registers). For an enabled upper row
use the triple input of e, or form it by [the full rows](Uniform2754WorkerThreeUpperInputs.md#3-making-the-full-rows).
The name for saving marks has no effect after this input
is formed. Start the owner at the given p with its fresh
cache, zero base and [the menu invariant](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant). Use the two
banks of [the counts and their order](Uniform2754WorkerThreeUpperInputs.md#4-building-and-reading-the-count-tables), a valid incoming
carry and the reset refusal word of [the launch frame](Uniform2754WorkerThreeUpperInputs.md#53-two-memory-intervals-across-the-calls).
These data can be supplied before calling the local
routines, even for an address with no actual launch.
The unavailable carry has the valid default zero.

At a nonroot request use a descent or resumption of
[the interrupted search](Uniform2754WorkerThreeSelection.md#41-an-interrupted-search), then the [append and twin rules](Uniform2754WorkerThreeSelection.md#3-what-an-append-records)
for one completion. Their range tests and live registers
use only entries already present, the fixed header and
the reply at the requested packet. On a root match use
[the offer branch](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root) with the same two ordered pointers.
The decoded draw and screen use the supplied banks, carry,
counter and this reply alone. The stores preserve the
saved partner cursor, count and entries through a continuing
callback. The local memory bounds in §1.4 apply at each
of these steps. They require neither a later response
from a child nor success of the parent. Thus one may
iterate these instruction effects up to the stopping
point of the first-list proof without using its conclusion
as a frame hypothesis.

The `first` implication still holds after installing a
fresh block by [the replacement argument](Uniform2754WorkerThreeUpperLaw.md#61-all-four-local-rows). Each upper
witness fixes that entire fresh block. At the owner, off
the short event and exhaustion a finite first exit at
one contradicts the bit. Use the loss bound from that
same argument at each row, without a multiplicity for
the possible witnesses. This constructs fp. Hence we
have `Laws keys fail` by `law2752` and ε ≤ 2^−160 by
[usableMass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/MomentKeyMass.lean#L73-L88).

Use [the joint sampling proof](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation) **before** its last sum over
D⁺ outside D in (4). More explicitly, in [the product calculation](Uniform2754WorkerThreeJointLoss.md#22-conditioning-for-the-quote-averaging-for-the-input-fees)
keep the whole source assignment. At fixed ρ,sk
each normalized block has the uniform conditional law after
averaging its record. The change of base is a permutation
given the deep bank. Include all unused originals under ρ
and all salt and message placeholders. At each remaining
coordinate use independent background. Thus each additional
source coordinate, even a placeholder at a frame, contributes
a factor 1/M with M = 2^256. For every y on D⁺,

    Pr[K = (r,k,y)] = nu(r) · |SecretKey|^−1 · M^(−|D⁺|).

Use this very law for `law2752` and `usableMass`. Condition
the auxiliary coin on this entire K in §3.1. On the other
side of the change of variables keep D⁺ too. The physical
frame and salt answers there come from the decoder and
starts, and the background at other extra coordinates is
unchanged. This gives the installed destination of (1)
including the honest tests. In particular the free-word move
preserves the whole mask, carries, records and activities,
even at addresses not used on that path. The hypotheses
on the local labels, cached tips, deep arrays and owner
blocks are those of [the upper construction](Uniform2754WorkerThreeUpperLaw.md#2-draw-the-chains-before-locating-their-replies),
[the independent deep placements](Uniform2754WorkerThreeDeepRead.md#22-one-independent-reduction-at-every-deep-location) and
[the physical owner record](Uniform2754WorkerThreePhysicalMenu.md#3-the-law-of-one-block). The selected sets and all
releases used below refer to these same records.

## 3. A tree and a total timed channel

### 3.1 Before the service tape

Condition on K **only for quoting**. Supply the following
auxiliary coin b by its actual conditional law in §2. Keep
the prepared records, functions, background, unused originals,
high salt parts, tp and any other required auxiliary data.
Use the prescribed HT3 pair to form the key and argument
token as in [the three key calls](Uniform2754WorkerThreeUpperLaw.md#34-key-calls-and-remaining-cells), with the stated default
pair on no successful record. On All they agree with the
machine by [the common top](Uniform2754WorkerThreeSignerVisit.md#2-a-common-top-and-the-key). There is no test of All in
choosing the pair.

At a usable K choose [the input v](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754FinalPEvent.lean#L48-L52) with `oth = pure false`
and the [physical carry](Uniform2754WorkerThreeMaskCosts.md#2-a-single-decoder-and-two-disjoint-ranges) at this pair. Its `other` bound has
left side zero. Use the strong game on a strong key, the
wide game otherwise. Strong implies usable. Put

    dec = decoderP Π v (fail K),    dd₀ = decodeLaw dec.

Add a draw i of SF dec to b. Use fresh starts r, a tabulation
H of dd₀ and a tape d of q independent uniform words, mutually
independent given the preparations and i. Their start and
option laws are those of [the decoder identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPOuterDecoderP.lean#L40-L55) and
[the two placements](Uniform2754WorkerThreeMaskCosts.md#32-which-randomness-can-be-fixed). At a frame l answer using i(l,H(l)).
The product of i and H restores the uniform message table
by [raw_ev](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverOuterRawLaw.lean#L47-L55). On support the answer decodes back to H(l).
The high salt part together with r restores the full seed
reply. The old placeholders in K never supply these replies.

For the comparison take a common finite type for (b,d).
For example take the disjoint union of the finite supports
of b over all K, plus a default, times the q-word tape type.
At each key give the other tags weight zero. These masses
are rational by finite counting, conditioning on nonempty
fibres, and the finite tape laws. Use the stopped player
and any quiet v at unused entries. On unusable keys take
the default with the fair tape, set amount to one, and use
the fresh physical law with no exchanges. This handles
the `other` field. The positive support for K follows from
[the installed key distribution](Uniform2754WorkerThreeMaskCosts.md#6-averaging-over-installed-coefficients). The auxiliary law of
(b,d) is fixed before a price row or lifetime is selected.
The channel at a fixed b may use a stored prescription
only after the release rule for that history grants it.
The observer may compare to hidden words but cannot use
the comparisons to alter any channel reply.

### 3.2 Insertions and safety

Let j⋆ be the one-block query with integer 255. This is in
D ⊆ D⁺, unframed by [the message header](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29MessageWords.lean#L10-L20), and outside the
reserved classes. Indeed the ordinary packet tags are 0,
1, 4 and 231, the salt seed has tag 2 and frames have tag 3.
Use its one fixed background word even at an original
player ask. Write Rₖ(t) for k ordinary asks at j⋆ ignoring
their answers and continuing at t.

Start with `compile pg (underCap a q) tp pk` at the actual
sizes. Translate recursively to internal signature size
2796 using [the ticket encoding](Uniform2754WorkerThreeLookup.md#31-an-internal-reply-type) with left inverse unpack.

    done z     ↦ done z
    ask j k    ↦ ask j (fun w => translate (k w))
    sign m k   ↦ R_B (sign m (fun w => translate (k (unpack w).2)))

Call the resulting tree t. Use R₄(t) as the program for
the reader. Thus the original continuation sees only the
original option. A missing option and a present zero
signature are distinct. The ticket is retained even on
absence. All verifier asks in that continuation remain
asks. Only the internal tree uses the larger type.

For each [permitted L](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnStopped.lean#L31), [under_safe](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverUnderCap.lean#L16-L35) gives safety of the
starting tree. Induct on the raw tree simultaneously for
all L in [Raw.Safe](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverLimitedSafe.lean#L15-L19). A done is safe. Every answer at an ask
uses the same induction at L. A sign requires L = l+1 and
gives safety for every original option at l. In particular
it gives that safety at `(unpack w).2` for every w, including
malformed encodings. Each added ask has the same safe
continuation for every response. This proves safety of
R₄(t) for the required lifetimes on the entire tree.

### 3.3 Channel fields on every reverse history

Use [Channel](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverTrace.lean#L20-L35) with coordinate type `Empty × Coord`, the
unique label function and `grant` constantly false. Ignore
the empty view. At histories shorter than four use fixed
fields, returning the background at j⋆. At other histories
delete the oldest four events. Call the remainder e and
write j for its length. Decode all earlier sign replies,
including absent options. Compute the lower helper sets
from those tickets by [the routing rule](Uniform2754WorkerThreeLookup.md#7-the-actual-choice-of-release-sets), and the upper
suffixes by [the qualification rule](Uniform2754WorkerThreeIssuedLeaves.md#31-which-suffixes-are-open). Use total defaults
on malformed data. None of this inspects the observer's
hits or memory.

* **Payload.** Add the *current* ticket for the delivery
  calculation. Use [the physical payload](Uniform2754WorkerThreeDeepRead.md#51-a-rule-on-every-history) for the 180
  fields and the pack. In particular the 86 cuts use the
  open upper suffixes at the prescribed indices. Missing
  required records give absence. Encode the ticket and
  resulting option, including on failure. The update of
  the past occurs when this issue is recorded.
* **Fibre.** At frame l and option z return i(l,z).
  Off frames take zero.
* **Other.** At j⋆ give the fixed word. At all candidate
  coefficient and salt-seed addresses use background,
  without consulting the secret. Use [the deep rules](Uniform2754WorkerThreeDeepRead.md#32-unframed-first-reads),
  [the owner rules](Uniform2754WorkerThreePhysicalMenu.md#4-the-service-and-its-input-tests) and [the upper rules](Uniform2754WorkerThreeIssuedLeaves.md#32-public-reads) on their
  respective classes. At a first free read use d(4+j).
  When an input needed to select a prescription is still
  hidden, also use d(4+j) without checking that input.
  At an available prescription give its full reply.
  Use fixed background elsewhere and a fixed default
  for a tape index out of range.

Use [hashBranch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverTrace.lean#L42-L60) for the actual cache, including on
framed repeats. The lower and upper rules at absent
openings or records apply on losing paths too. The sign
channel does not run the physical signer privately. At a
history of length h < q the first three fields are fixed
before d. The last is fixed or uses only d(h), since
4+j = h. Two tapes equal there give equality of all four
functions at that history. This proves [Timed V 0](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverLiveTimed.lean#L42-L45),
including for histories with arbitrary contents in the
four positions to be dropped.

### 3.4 Why one address works

Run the N-step suffix with history initially empty on
the last N words. Prepending the four asks in §3.2 adds
four copies of the fixed j⋆ observation. By [cached](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverService.lean#L25-L28) any
ask different from j⋆ has exactly its suffix cache result.
For j⋆ itself, a cache hit on just the prefix gives the
same answer as the uncached suffix rule. Every later hit
does too. The projected step is one ordinary action in
all cases, and [erun](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnTabs.lean#L149-L166) leaves the digest core and lifetime
unchanged there. Induction on the suffix now gives the
same branches and observations after dropping the oldest
four. It includes a suffix ending partway through R_B
and one already done at its start.

In particular the extra reads never exchange a word.
The first-use flags for free cells, processed tickets
and all information for the releases are identical.
This proves the same permutation and input estimates as
[the separate-prefix construction](Uniform2754WorkerThreeJointLoss.md#32-a-prefix-of-the-pricing-tree) with j⋆ used for
both purposes. No assertion that the player avoids j⋆
was made. For the physical transcript erase the inserted
steps by their **constructor positions**, keeping every
original ask at j⋆. Filtering by address would also delete
those original asks. For the fee counter D⋆ delete just the
initial four positions. Count every later ask at j⋆, even
inside an unfinished pre-sign block.

## 4. A single policy for every price

### 4.1 Choices and validity

Take [ExtPolicy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L47-L67) in **ExtMeterB**, with unit memory and
the unique next-state map. Let e be the number of saved
slots. Use [the action table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterRates.lean#L64-L91), with one additional rate.
Throughout, m = ceil(2^64/131)/2^185, γ = m/(1−24m),
γ′ = (1+2^−60)γ and v₀ = ceil(2^64/135)/2^185.
For each observation take the **first** applicable rule
below. Choose the rate and mark predicate from the fixed
preparations, slot count and pre-step snapshot. Apply the
predicate to this action's word afterwards. A blank test
means false.

| Observation | Rate or row | Mark |
|---|---:|---|
| Missing | 11 | |
| Present done, sign or framed ask | 0 | |
| Any ask at j⋆ | 6 | |
| Other repeated ask | 0 | |
| Coefficient or salt-seed form, bottom seed | 6 | |
| Deep (j,e) = (45,33) | 8 | Target if free |
| Deep (j,e) = (45,34) | 7 | Target if free |
| Other nonseed deep or quarter | 2 | Target if free |
| Middle | (1,γ′,m) | Target if free |
| Owner root or join | 3 | Target if free |
| Judge draw | 5 | Target if free |
| Chain at s = 0 or s > 0 | 10 or 9 respectively | Next label if free |
| Single tip or HT join | 4 | Target if free |
| Free first nonterminal of a linked family | 11 | |
| Free first linked terminal with ordered chain and e ≥ r−1 | 12 or 13 | Target |
| Other | 0 | |

In the last linked line r is 2 at a double tip, 3 at the
key. Use [the two linked families](Uniform2754WorkerThreeReaderLinks.md#32-the-two-concrete-families), so the HT joins in
row 4 exclude the key merge. In the deep rows e in
(j,e) denotes the **output degree** at [the specified locations](Uniform2754WorkerThreeDeepRead.md#42-output-tests-on-the-same-steps).
At (45,33) the operand is the degree 34 guard, with fee
bound v₀ and hit bound m. At (45,34) the operand is the
low 128 bits at degree 35, with fee f and hit bound v₀.
The degree 35 request itself is a bottom seed with no
mark. In the middle use [the selected owner record](Uniform2754WorkerThreePhysicalMenu.md#42-middle-calls).
Use the [upper targets](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions) unchanged. If a target is missing
use no mark. The choice at a deep, quarter or middle site
can set just the fee to zero when its input test is not
live. We use exactly the live fee there. At a chain step
always retain the fee on its first read, even when open.
On a first candidate seed query charge f, testing a single
candidate at the indicated placement. Use zero fee on
unrelated background. All repeated j⋆ asks charge f,
even on cache hits.

These are disjoint address and stage tests on the physical
ranges. Use full packet shape, including width, offsets
and legal indices, before deciding a target. For other
snapshots outside these ranges take row 0. No condition on
consistency of the history is needed. The first two lines
give the idle fields literally, even if a sign does not
have an allowance. Saving a slot on a framed or sign
action would violate `idle_frame`. With each update
e′ = e+1−k in [stepState](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L69-L81), k ≤ e+1 by the explicit
guard, including on impossible inputs.

The table rows have `Valid`. Decreasing a nonnegative
fee preserves validity. For the new row use
[the middle bound](Uniform2754WorkerThreePhysicalMenu.md#51-one-test-at-a-first-read), namely γ′ ≤ f and γ′+m ≤ c₀ with
c₀ = [Alt131.c](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alt131.lean#L104-L105). At one slot this is precisely
[the last validity inequality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterRates.lean#L32-L44). For incidence take the
pre-step state as given. There is at most one fixed target
on one fresh uniform word. The projection bounds m, 2m
and 4m apply with 121, 120 and 119 low bits respectively.
For the guard use ceil(2^64/135)/2^185 ≤ `rateV`. For
the judge use 128070/2^144. At the key use 5f+6f².
These bounds, including the comparison to rows 7–10 and
12–13, follow from [the lower tests](Uniform2754WorkerThreeDeepRead.md#42-output-tests-on-the-same-steps) and [the upper targets](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions).
This proves incidence even if earlier supplied responses
were arbitrary. On an actual ordered linked path the guard
cannot fail. Each saved first read determines its successor
address, so two different terminal first reads cannot use
the same saved read by [the disjointness argument](Uniform2754WorkerThreeReaderLinks.md#31-which-actions-count).

### 4.2 Terminal reward and Comparison

Fix a usable K and a supported b. Write g for the game of
§3.1 and pg′ for R₄(t). For each d take

    AA d = ((V d).project P.x pg′ [] (fun _ => false)).player,
    RR d = rewardExt P pg′ d (V d),

where P is the policy in §4.1. In [the table expectation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverVisible.lean#L45-L55)
at g, dd₀, AA d, q, L, RR d the two tabulations are exactly
the starts r and options H of §3.1. At each r,H the terminal
core is

    c = (erun (config g) r H (AA d) q L emptyCore).1.

This is [the ending](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverCapped.lean#L59-L61) of V d by definition. Apply
[terminal replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverRecoveredStates.lean#L41-L50) with [the empty invariant](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnEagerInv.lean#L232-L240) and §3.2.
The two inputs to [the terminal lookups](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverReadout.lean#L17-L22) are c and
`z = {c with otherBad := false}`. They agree on `mst` and
`cache`, which also fixes [the signed predicate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnEagerInv.lean#L311-L312). Thus
`revisedExt` at z recovers the actual pre-step snapshots
using H and the openings at r,H. This includes a framed
repeat by [tickAsk](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverTrace.lean#L73-L83) and an issue with absent payload
by [tickSign](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverTrace.lean#L85-L92).

Now unfold [rewardExt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L97-L105). Induction in [the state recurrence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBaseB.lean#L68-L81)
from initial memory and zero saved slots gives the same
memory, balances and choices on these two snapshot lists.
Each of the four initial choices spends one slot, charges f
and marks nothing. Each missing index after a halt charges
zero and never marks by `idle_none`. Write T for the sum
of the N suffix fees, including the zero terms. Then

    (RR d).fee z = 4 f + T,
    (RR d).hit z ↔ some suffix choice marks its word.

Let η indicate the union of [the signal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnSignal.lean#L16-L18) at c and a
suffix mark, counted once. In [readout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverVisible.lean#L41-L55) the signal is tested at c,
the hit and fee at z. The fee is added even on a signal.
Consequently

    readout g (RR d) c = 4 f + T + η,
    tables g dd₀ (AA d) q L (RR d) = E_{r,H}[4 f + T + η].

This is a fixed-d identity. No conditioning on an absence
of hits has entered either expectation.

Set n(K,b,d) = 0. On U use the mean of this readout at
L = 2^40 given K for `amount K`, including the mean over
b. Off U take one. Use zero gap everywhere. In particular

    E_keys amount = 4 f u + E(T + η) + ε,                         (3)

setting the suffix terms to zero off U. The marks and
fees at all histories have been defined before inspecting
a win or any hit. The mean is finite since the fees sum
to at most q f.

For any permitted L different from 2^40 we have L = q
and q ≤ 2^40, so [Scene.both](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverOuterPack.lean#L50-L63) gives identical terminal
cores. For either lifetime use [posted_pay_ext](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPExtMeterBound.lean#L484-L495) with the
decoder law of §3.1, the safety proof of §3.2, the quiet
game and timing of §3.3. For each row w this gives

    E_{d,r,H}[4 f + T + η]
        ≤ avg (fair q) (Stopped.Reader.posted g AA q L w).

Unfold [the reader's posted value](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverLists.lean#L45-L46) at d. It is

    ENNReal.ofReal
      ((sample g (AA d) q L w).law.ev
        (Stopped.charge g (AA d) q L w) : ℝ)
      = ENNReal.ofReal (Strong2754P.quote q g (AA d) L w : ℝ)

by [the quote definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPSchedule.lean#L85-L87) with the very same
[charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Alias29ColumnStopped.lean#L26-L37). Use the fixed L,w here. The infimum in
`Stopped.posted` does not enter. By [nonnegative quotes](Uniform2754WorkerThreeMaskCosts.md#31-an-amount-for-which-this-is-a-theorem)
and [avg_nonneg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754TransportBottomDriverTapePrice.lean#L16-L22) we can average these casts first over d,
then over b, and move the cast outside. This is the
expectation for the coin (b,d) of §3.1, since d has law
`fair q` conditional on b. Zero-weight tags add nothing.

For strong h substitute
g = (postedMasked Π v (fail K) h).game, obtaining
`mainCost` inside the cast and thus `Comparison.main`.
For usable h off strong substitute
g = Wide.Scan2754P.game Π (Wide.data h) v and L = 2^40.
In [the two costs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2752FinalPAveraged.lean#L71-L85) the extra term in `rareCost` is then
zero at each coin since n = 0, even with zero tries.
This gives `Comparison.rare`. The amount one on the
remaining keys gives `Comparison.other`.

## 5. The top on the same experiment

### 5.1 One union

Count the following in the N-step suffix, all zero off U.

| Term | Event or count |
|---|---|
| A₀ | Deep, quarter and seed input hits |
| M | Middle input hits |
| A | Hidden upper chain input hits |
| I | First inactive issuing event of [the prefix comparison](Uniform2754WorkerThreeLaunchPrice.md#31-which-witnesses-are-needed), with A included among the prior exclusions |
| Bₗ | Exceptional linked events of [the other orders and prescribed stages](Uniform2754WorkerThreeReaderLinks.md#4-other-first-read-orders) |
| D⋆ | All suffix asks at j⋆ |
| Z | Live middle tests |

We use I and Bₗ as indicators. On every supported draw,

    X ≤ 1[¬U] + A₀ + M + A + I + η + Bₗ.                           (4)

Here is the implication when X = 1 and U holds. Suppose
all the indicated suffix terms on the right vanish.
The same key starts the two plays. Compare original
commands in order. At a framed read the fibre identity
gives the physical word. At a first ordinary read use
the destination equality of [the free-word move](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation), the
available prescriptions and the input tests. A skipped
genuine request would give a hit. For a cached read use
its first response. At an active issue the mask is
[compatible on all visits](Uniform2754WorkerThreeUpperLaw.md#42-agreement-replacement-and-actual-signs), including retries, zero
returns and bitmap skips. Hence [identification at issue](Uniform2754WorkerThreeIssueLog.md#52-identification-at-issue)
and [the posted walk](Uniform2754WorkerThreeIssueLog.md#53-using-the-posted-walk-unchanged) give the actual opening even
after a cached read. The current grants are already
available, so [the issued payload](Uniform2754WorkerThreeDeepRead.md#52-agreement-including-before-a-later-failed-sign) is the actual option,
with the earlier paired replies still recoverable. This
uses the last writers of [the signer path](Uniform2754WorkerThreeSignerVisit.md#52-the-only-issuing-branch). A first
inactive issue would give I since (2) puts its B asks
and command within the suffix. This induction covers
every sign and reaches the verifier on the actual log.

Use [the accepting trace](Uniform2754WorkerThreeUpperTrace.md#1-statement) and [the identified leaves](Uniform2754WorkerThreeIssuedLeaves.md#5-from-a-matching-endpoint-to-an-issue)
on this same prefix. Off marks and Bₗ the terminal key
pair is the selected one. At each tree use the selected
path, including discarded examinations in the prescribed
set. The last-three-column coverage forces a final step
at a known endpoint. Without A or a mark that step had
to be open at first read. This supplies a processed
active issue at the address **before** using its screened
word to identify the cuts. Descending to HT0 gives an
active issue at p. The owner and [lower descent](Uniform2754WorkerThreeDeepRead.md#6-consequence-for-verification) give
the genuine lower data and the helper tests. Neither
the HT0 place nor that earlier message was assumed
active in advance.

**Which core supplies the list.** Write H_dst for the
destination oracle. The starts are r of §3.1. The option
table called B in [Issue log §5.1](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table) is H of §4.2,
since on support

    H(x,m) = dec (H_dst(msg x m))

for every x,m by the fibre identity. Use the same posted
`config g` for the chronological annotation in
[Issue log §6](Uniform2754WorkerThreeIssueLog.md#6-which-log-entries-the-core-records) and for the run of §4.2.
This choice is valid on All by the posted walk argument.

Apply [Channel.projects](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2754TransportBottomDriverProjection.lean#L24-L61) to V d with
program pg′, empty history, no releases, budgets q and L
and the empty invariant. It identifies the entire result
of `erun` in §4.2 with `track`, including its first
component c. The [track recurrence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2754TransportBottomDriverTrace.lean#L73-L105)
also identifies that core at every processed prefix with
the chronological annotation of the corresponding physical
prefix. To see this, start both at `emptyCore` and erase
only the inserted positions of §3.4.

* An inserted ask is unframed. Its history and counter
  change but its core is fixed. Keep an original ask at
  j⋆. It too has no core update.
* For every original read, including a verifier read,
  both apply [askHash](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Alias29ColumnSync.lean#L21-L30) exactly when framed.
  The cache in tickAsk chooses the word delivered to the
  continuation. It does not suppress the core transition.
* By (2) both counters permit every sign, including a
  repeated one. Both apply [askSign](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Alias29ColumnSync.lean#L35-L42)
  once to the same message. The decoded payload continues
  the physical run by the response induction above.
  The update uses the opening, independently of the
  representation of that payload.

Stopping gives no further event. Thus c itself, before
the reset of `otherBad` in [readout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2754TransportBottomDriverVisible.lean#L46-L55),
has exactly the signed predicate, seen answers and list
of Issue log §6. In particular c.sd lists first issues of
distinct messages in reverse order, with equal digests at
different messages retained separately. The reward copy z
has the same list. The [signal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Alias29ColumnSignal.lean#L16-L20)
is tested at c.

For the submitted message m and salt x put
`A_msg = H_dst(msg x m)`. By [the common-core argument](Uniform2754WorkerThreeIssuedLeaves.md#54-one-processed-core-and-one-digest)
the processed verifier read gives this whole answer even
on reuse. Lower descent therefore supplies precisely
`Scan2754P.event Π c.sd A_msg.toFin`, premise 3 of
[the terminal implication](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication). In the signed
case [binding](Uniform2754WorkerThreeBytes.md#1-two-statements-to-use-in-descent) identifies the submitted bytes
in the actual log, contradicting the counted win. In
the other case the signal at c contradicts η = 0.
This proves (4). It also explains why no extra verifier
term, fee for failed private attempts, or second
indicator of the same signal is required.

### 5.2 Integrate without conditioning on a win

Let H₀ and H be the parts of T paid at the A₀ and A
families. The choices in §4 give pointwise

    H₀ + H + γ′ Z + f D⋆ ≤ T.

Use the unfiltered joint draw. At the smaller conditioning
of [the live tests](Uniform2754WorkerThreeIssuedLeaves.md#6-the-credits-and-the-two-averages), usability is fixed and

    E A₀ ≤ E H₀,      E M ≤ γ E Z,      E A ≤ E H.

The first estimate includes [the player reads of seeds](Uniform2754WorkerThreePlayerPath.md#4-payment-on-the-actual-comparison).
For A use [the hidden upper law](Uniform2754WorkerThreeUpperLaw.md#62-prices) with its own conditioning,
also fixing usability. At an interior step compare one
live input even with a wrong folded pair. At a start
condition only on the opened evaluations in that group.
The screen allows at most two per leaf. Conditioning on
the full source key K here could reveal the very input
being priced.

By [the projected marker argument](Uniform2754WorkerThreeLaunchPrice.md#4-transfer-to-the-serviced-path) on the destination
and [its transfer after the upper openings](Uniform2754WorkerThreeIssuedLeaves.md#34-the-comparison-before-a-first-inactive-issue),

    E I ≤ f E D⋆ + C₀ f E M + δ,
    δ = 2^−1500 + B · 2^40 f ε.

In this transfer (2) is needed on the witnessing path.
A second extension need only reproduce that prefix until
its charge or a middle hit at the indicated place. At an
earlier active issue its own compatible mask gives the
same opening. Equality of unrevealed options or a win on
the extension is unnecessary. The B asks preceding a
sign are all in D⋆. The four initial asks are excluded
from that count. At most 26 projected places can use
those B asks of one sign.

Use C₀ f ≤ 2^−60 so (1+C₀ f)γ ≤ γ′. Also
E Bₗ ≤ 6 N f² by [the linked bound](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions) on that same suffix.
Adding the estimates in (4) and using (3) gives

    E X ≤ ε + E(T + η) + δ + 6 N f²
        = E_keys amount − 4 f u + δ + 6 N f².                     (5)

All means are finite. The disintegration for (3), the
fibre estimates of the live inputs and the destination
projection are three different operations on this same
joint law.

### 5.3 Zero additive loss

In units of f, use N ≤ 2^127 and ε ≤ 2^−160. Then

    6 N f ≤ 3,
    4 ε + δ/f ≤ 4·2^−160 + 2^−1372 + 3115008·2^−120 < 2^−97,
    1 − 1/β = 1/(2^80+1) > 2^−81.

Thus 4 f u > f/β + δ + 6 N f². Substitution of (5)
into (1) gives

    win a Q ≤ β E_keys amount.                                     (6)

This is exactly [Reader2752.top](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L97-L101). In the
StoreUAV step one can add the nonnegative 2^−132
on the right. The deletion in (1) has
been paid once. There is no remaining debit to distribute
over keys. The zero gap gives the `loss` field directly
by [nonnegative perAction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754FinalOuter.lean#L16-L22), and n = 0 gives the required
bound by 2^41.

## 6. The numerical inputs for the leaf

Apply [security_images2752_rootCostV](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImagesRootCost.lean#L29-L41).
Section 1 supplies hkg. For the required range of Q
take the reader of §§1–5, including the universal row
facts at D⁺ and the joint record of §2. The remaining
hypotheses are the following three inputs.

Take the empty aligned set and [the 33-cell choice](Uniform2754WorkerThreeColumns.md). Write

    s₀ = 5713/4002,    M₁ = 10⁶ s₀ tableCost repairRate,
    H₁ = 10⁶ largeBill coreHeavy.

1. [RootCostV](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752ColumnsCellData.lean#L22-L36) for k=0 with 8≤i≤26 or k=1 with 11≤i≤24.
   Put n=i+1. For every j in Fin n with j.val < 8 and
   every natural r ≤ 48 require

       fee1 (nuLawProd k n (j.val+1)) (ZProd k n) (Th (t16Of k) r)
         ≤ unitCap k · (scRoot (width k) n j · productPage k i 0 (rsRoot j) r).

2. M₁ ≤ 10375, **one** repair rate in both columns.
3. H₁ ≤ 713.58, at the same coreHeavy as in `hh`.

The page is the checked table entry. The open comparison
bounds the actual root fee by that entry with the indicated
factors. This is a weaker requirement than constructing a
physical model and proving a bound against its cost.
[CellDataC.toV](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752FinalPProductAssemblyV.lean#L83-L118) composes the physical comparison
with `R.bound M`, using nonnegativity of the two factors.
A direct proof against the page suffices. The reader needs
no separate guard identification. On the chosen cells
[tbounds_of_rootCostV](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752ColumnsTBoundsCells.lean#L518-L522) gives the three
targets per cell. Elsewhere use [the scalar cells](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752ColumnsCellData.lean#L49-L58).

The local cost bounds M₁ and H₁ remain separate inputs.
For the arithmetic at [the target implication](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752ColumnsTBoundsCells.lean#L560-L580),
use [the three proved column ceilings](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752ColumnsTargets.lean#L126-L136).

Take a = 20000, dd = 1150 and c = 7046.28/10⁶ in
[StoreUAV](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752FinalPTopPoint36StoreUAV.lean#L35-L58), as in
[the budget calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752Security2752.lean#L108-L126).
Here a is a rational budget, independent of the opponent.
Then a+dd = 21150 and dd meets its cap. In μG the bounds are

| Field | Upper bound in μG | Ceiling in μG |
|---|---:|---:|
| hm | M₁ + 29625 ≤ 40000 | 40000 |
| hr | M₁ + 9625 ≤ 20000 | 20000 |
| hcol | 7046.28 | 7046.28 |
| hh | s₀ (H₁ + 92 + 2·10^−10) < 1150 | 1150 |

For hr the column ceiling includes the reserve
10⁶·30980811/151000000000000 once. For hcol the bound
is 0.36·19573 = 7046.28. The tighter
[earlier column estimates](Uniform2754WorkerThreeColumns.md#4-adding-the-columns) are unnecessary here.
For hh the exact unscaled cap on H₁ is
702879999999803/985000000000. The power correction is inside
[the ratio](https://github.com/bramcohen/shrincsplus-ring-golf/blob/32dcc5c6bcb008c9985d5a703a08378f26accb0b/src/Uniform2754DrawPScale.lean#L14-L16) as in the theorem.

For a required budget use keys and fail from §2,
Msg = Message, the coin, input and drivers in §§3–4,
amount in §4.2, n and gap zero and actual = win a Q
(here a denotes the opponent again). The Comparison is
§4.2, the law is §2.2 and the top estimate is (6).
The [reader theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/Uniform2752SecurityImages2752.lean#L106-L134) uses the resulting bound

    win a Q ≤ ENNReal.ofReal (((Q:ℚ) * (1/2^127)):ℝ).

Pushing the rational cast through the product and power
gives exactly the real expression in the `leaf` field.
Together with §1.1 and the reflexive link this proves the
claimed implication. The proof uses the actual machine
counter all the way to this last cast. It does not assume
a pointwise price for a single fixed oracle.

## 7. Checks

From a checkout with the pinned Git history, run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeMachineReader.py
```

[The replay](scripts/Uniform2754WorkerThreeMachineReader.py)
compares the 366 local Lean sources under `Images2752`
with the same paths at eight earlier image pins and
the reader pin. It checks the source interfaces, call and
rate arithmetic, the worst endpoint in §5.3 and the ceilings
in §6. It also checks the two core transitions and counts
33·8·49 = 12,936 index cases in the checked-page input.
This count does not evaluate the inequalities.

The replay tests 49,152 suffix histories with a shared j⋆, cache
hits, internal ticket replies and early stopping. It replays
the suffix fees and marks from each toy log, separating
inserted asks by position and testing both signal values.
The source checks cover the enlarged domain, the two sides
of the payment theorem and the two quote definitions. A
further 120,960 histories exercise linked slots.
[The separate column replay](scripts/Uniform2754WorkerThreeColumns.py)
recomputes the inputs for the three ordinary totals.
The finite tests do not prove the image premises, the
root comparisons against the checked pages or the low
and high costs.
They do not build Lean.
