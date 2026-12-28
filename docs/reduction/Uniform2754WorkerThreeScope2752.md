# Which obligations reach the 2,752-byte certificate?

**Paper dependency check at [efbd8bc74](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/docs/reduction/TopInputs2752.md).**
Use [`top2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputs.lean#L29-L79)
or its [composed version](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputsComposed.lean#L81-L120).
Both take the same honest evidence and the same family of readers.
This note traces the premises of the
[Machine reader](Uniform2754WorkerThreeMachineReader.md) construction.
The construction in Lean remains open.

| Question | Answer on this route |
|---|---|
| Is a public transcript hypothesis needed for paid retry? | No. The honest estimate uses a fixed message and a tape of answers. A separate public-prefix fact holds for the serviced security comparison in §1. |
| Is the read before release or a good offer without a return paid? | Yes, for the implication about counted wins under the reader premises. There is no separate bound on the frequency of either observation. |
| Must the estimate hold uniformly over players? | Yes for the conclusion and constants. The witnesses can depend on both the player and the horizon. |
| Do the two rows with the trivial cover fit? | Yes on paper. [Unrestricted sums](Uniform2754WorkerThreeDeepFull.md) gives 388,974,387 and 9,278,169 ticks. |
| Which old physical obligations remain? | §5 maps all eleven rows to the evidence used here. The old service interface has no direct consumer at this top. |

## 1. Salt and the public prefix

### The honest sign

For the compression moment, fix the key and message first. In
[`tape_expect`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/HonestSaltProbability.lean#L55-L74)
the argument sees the outside hash with the message family hidden,
and the consecutive answer tape selected by the seed. The seed itself
is outside that family. Fixing the outside therefore fixes the
indices. They are distinct at fuel 2²⁵, so averaging over the message
family gives an independent tape. The original answers at those
same indices cannot also be passed as extra inputs.

[`Access.resample`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/PaidPrefixRefresh.lean#L36-L72)
then needs invariance of the outside mean for each fixed current
answer, preservation of the weighted prefix on its support and
the local joint price inequality.
[`paid_of_rates_avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752PaidFromAvg.lean#L59-L84)
uses `paintMean` and the inclusion of locked coordinates in the kept
set for the first two. The actual visit and prices still need the
read restrictions, the history and the local bounds of
[Stationary](Uniform2754WorkerThreeStationary.md).
The [give-up proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/SignRetryPrefix2752.lean#L51-L70)
also works one key and one message at a time. It keeps the key
event and requires separation from the message family. Neither
argument conditions on an adaptive player's public transcript.

### The security comparison

Here is a precise prefix statement for the usable branch of
[Machine reader §§3–4](Uniform2754WorkerThreeMachineReader.md#3-a-tree-and-a-total-timed-channel).
Fix m and all independent preparations, player coins, the decoder,
the fibre choices, the option table H, the service tape and all
starts except r(m). Use the unfiltered serviced play with fixed
action and sign budgets. Stop immediately before answering the first
sign command at m, including the command itself. If no such command
is reached, keep the stopped play. The public commands and replies
up to this cut, including the stopping case, are constant in r(m).
Consequently for any set P of these prefixes and set U of starts,

    Pr[prefix ∈ P, r(m) ∈ U] = Pr[prefix ∈ P] · |U| / 2^92

under the product draw of [Mask costs §3.2](Uniform2754WorkerThreeMaskCosts.md).
The identity also holds after averaging the fixed independent data.

To see constancy, compare two runs differing just at r(m).
Induct on the shared command prefix in
[`tickAsk` and `tickSign`](../../src/Uniform2754TransportBottomDriverTrace.lean).
The state needed for the induction consists of the continuation,
public history, grants, remaining steps and remaining sign budget.
A framed query at any (x,m′) gets its cached answer or the fibre
reply at H(x,m′). An unframed query uses the shared history and the same
channel, including background at every candidate salt-seed address.
A sign at m′ ≠ m uses [`opening d r H m′`](../../src/Alias29ColumnSync.lean),
which among the starts reads just r(m′). Its grants and payload
use the same history and preparations. The stopping tests have the
same budgets. Thus each reply and subsequent command agree up to
the cut. In particular
the sign that ends the prefix can be chosen adaptively.

A framed read can run `etouch` before the first sign. Its **internal**
walk and cache may depend on r(m). Only the public projection
was compared. Also an actual public request can read the true
seed reply. [Player path §4](Uniform2754WorkerThreePlayerPath.md#4-payment-on-the-actual-comparison)
charges a genuine read on the common prefix through its command,
even if the reply happens to agree. Count row 6 once. A divergence
strictly before that command needs its own comparison case.
No independence of the unrestricted physical transcript, or of a
distribution filtered by `All` or a win, is required.

## 2. A good HT0 draw and the time of its first public read

[Signer visit §6.3](Uniform2754WorkerThreeSignerVisit.md#63-many-calls-one-selected-packet)
and [Changing the base §6](Uniform2754WorkerThreeRebase.md#6-the-last-good-packet-and-the-release-time)
stop at identification and absence of release. The later implication
uses the following order on the *same* history, including verifier
reads. Use the event names of [Machine reader §5](Uniform2754WorkerThreeMachineReader.md#5-the-top-on-the-same-experiment).

1. Work on a counted win retained by `All`, with usable key and
   none of the terms A₀, M, A, I, η or Bₗ firing. On this prefix
   every sign has its true response and processed ticket.
   A first inactive **issue** would already give I by
   [Launch price §4](Uniform2754WorkerThreeLaunchPrice.md#4-transfer-to-the-serviced-path).
   A good draw alone is not an issue.
2. Descend from the key. At each selected tree the agreeing last
   three endpoints force an actual last step in one of the
   last three columns by [Issued leaves §5.1](Uniform2754WorkerThreeIssuedLeaves.md#51-a-chain-implication-at-every-submitted-step).
   At that step's **first public read**, a free reply matching
   the endpoint would mark. At a prescribed step a still-hidden
   input would give A. Hence a qualifying ticket had already
   opened the chain then. This argument precedes the use of
   any selected judge word at the leaf.
3. [Issued leaves §5.2](Uniform2754WorkerThreeIssuedLeaves.md#52-descent-through-the-four-trees)
   now gives an active issue at the submitted HT0 place p.
   If a veto prevents success there, such a ticket is impossible.
   An interruption alone gives no ticket either. If there is a
   later issue, the opening must still precede the relevant
   chain read. The reasoning does not rule out an earlier
   **judge** read, which is a different request.
4. With that issue established, the carry and accepted word
   are fixed. At an active p a prescribed HT0 draw has a fixed
   address and recorded reply, available even before a release.
   The first read of a free draw uses the fresh word. Matching
   the selected word at that carry gives the row 5 mark at
   rate 128070/2¹⁴⁴. Repeats use the cache. See
   [Physical menu §§4.3–5.2](Uniform2754WorkerThreePhysicalMenu.md#43-all-remaining-cases-and-the-destination)
   and the [action table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752FinalPExtMeterRates.lean#L64-L91).
   The mark is chosen from the record before the fresh word.
   Descent uses it only after identifying the issue. This avoids
   conditioning a price on a later successful comparison.

Thus a guessed **prescribed** packet need not itself be rare.
A later release never cancels a first-read input hit. Distinct
hidden lower operands are still subject to the live tests of
[Deep read](Uniform2754WorkerThreeDeepRead.md) and Physical menu.
On the remaining path descent gives the lower event. In the signed
case [byte binding](Uniform2754WorkerThreeBytes.md) contradicts the
counted win. Otherwise the signal contradicts η = 0. This proves
the coverage implication with no extra fee for a veto, a failed
internal attempt or an early prescribed judge read.

## 3. Quantifiers at the top

[`Submission.Security`](../../src/ShrincsGolf/Statements.lean)
requires the same Q/2¹²⁷ bound for **every** player a and Q ≥ 1.
[`security_images2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752SecurityImages2752.lean#L106-L134)
uses the keygen call floor to give zero below 380,724, including
Q = 1,2. [`security_of_leaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752Leaf221Glue.lean#L47-L70)
uses probability at most one above the remaining range.
The reader input in the middle is

    ∀ a Q, 380724 ≤ Q → Q − 2 ≤ 2^127 → Reader2752 a Q.

The [reader fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752SecurityImages2752.lean#L77-L101)
sit **inside** these quantifiers. The finite domain can include
the particular player's run domain. Coins, capped tree, rows,
amount and comparison can be constructed for that a,Q. Each
construction uses the same `point2752` and bias factor, with zero
gap and n in `cmp`. The common numerical bounds and
all-table keygen floor remain outside R. No maximum over all
players' domains or single tape length for all players is needed.
A construction for just one player would leave R open.

## 4. Trivial cover

The [calculation](Uniform2754WorkerThreeDeepFull.md) keeps the
count limits internally and pays for their complement within
each of the two date ranges. It uses no 303,597-tick credit from
the external cover. This answers both rows with `A := True` in
[Top inputs §3 item 2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/docs/reduction/TopInputs2752.md#L131-L137).
The sweep, final dates and joint interior sum are separate inputs.

## 5. The old physical checklist

The [eleven rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/docs/CHECKLIST.md#L560-L571)
include one checked row about an ideal program. The table follows
their order. The right column names evidence **needed to implement**
the current paper construction. A citation gives a place to prove
the fact, without claiming a checked machine theorem.

| # | Earlier subject | What remains for the current route |
|---:|---|---|
| 1 | Common law | Keep one joint source and installed destination, with coins, masks and records. Prove the source marginal and record equality in `RowsPremise` and the destination law for `top`. [Upper law §5](Uniform2754WorkerThreeUpperLaw.md#5-joining-the-source-and-moving-the-free-words) does the joint construction. A separate legacy packet variable is unnecessary. |
| 2 | Packet ranges and tips | Redo at 2,752. Prove actual header, address, block and tip classification, domain inclusion beyond `hDm` as used by the comparison, and the footprints. See Machine reader §§1.2, 1.4 and 2.1, [Reader links §3.2](Uniform2754WorkerThreeReaderLinks.md#32-the-two-concrete-families). |
| 3 | Ideal high-seed factorization (checked there) | Retire the ideal theorem as a prerequisite. Prove that the prepared data and serviced path used in [Player path §4.1](Uniform2754WorkerThreePlayerPath.md#41-why-the-list-can-be-fixed-first) permit the specified variations of the key halves. Keep the actual seed placements and hits. |
| 4 | Positive raw rows | Replace the selected-row predicate by `ft, fs, fb, fo` on all required rows, `rows`, the common key, and the actual call and budget arguments. Machine reader §§1–2 include never-visited addresses and unfinished runs. |
| 5 | Signer and opening | Keep agreement at each active issue through skips, failed visits and retries. [Issue log §§4–6](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask) identifies the first present opening and processed helpers. A first inactive issue is priced separately. |
| 6 | Fields and sends | Keep the current-ticket release rule and actual payload and byte agreement on contributing paths. Supply total defaults elsewhere. [Signer slots](Uniform2754WorkerThreeSignerSlots.md), [Lookup](Uniform2754WorkerThreeLookup.md) and Deep read §5 replace the old all-path send representation. |
| 7 | Independence | Keep the physical record, mask invariance and unexamined-word product, including failure classes and inactive places. Use [Upper law §§4–5](Uniform2754WorkerThreeUpperLaw.md#4-a-witness-depending-only-on-the-fixed-set) and Physical menu §§3–4. |
| 8 | Hidden inputs and outputs | Keep the disjoint tests on one serviced history. Use the linked slots and the extended policy of Machine reader §4, with the input averages of §5.2. The old two-start interpolation has no role here. |
| 9 | Repeats and exceptions | Keep first-read cache agreement, inactive launch, linked first-read orders, unusable mass and the single completeness deletion. Use Machine reader §§1.2 and 5. The four initial reads cover the residual in §5.3, conditional on those estimates. |
| 10 | Accepting trace (R2) | Keep arbitrary-byte verification, upper and lower descent and binding to the actual log. See [Upper trace](Uniform2754WorkerThreeUpperTrace.md), Issued leaves §5, Deep read §6 and [Bytes](Uniform2754WorkerThreeBytes.md). This is still needed in the proof of `top`. |
| 11 | Integration | Supply `cmp` and `top` at the same amount, with the actual machine counter. Obtain completeness first from [`honest_of_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Assembly2752Limits.lean#L43-L65) on the same honest evidence. The honest retry bound enters there. No separate old retry invoice is added to the reader. |

In particular the top still needs a construction of R, the image
facts, the honest evidence, the keygen floor and the numerical
inputs. The table locates uses of the old rows. It does not import
their old constants, an ideal `LocalMatches` proof or an independent
charge for each row.
