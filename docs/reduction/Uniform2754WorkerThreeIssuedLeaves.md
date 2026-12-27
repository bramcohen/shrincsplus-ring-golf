# An accepted path needs an issued leaf

**Give the reader the endpoints. Give it a chain suffix only at
a processed active issue.** Once the last three endpoints have
been identified, a successful verification must have reached a
leaf with such an issue, outside the priced events. At HT0 this
identifies the whole place. The argument does not require
equality of the earlier and submitted messages or salts.

This is a conditional paper proof of the three implications in
[A signed comparison §6](Uniform2754WorkerThreeJointLoss.md#6-which-wins-remain).
It uses the 2,752-byte images. It does **not** construct the
upper sampling law. Section 2 states exactly what is needed
from that law. The proof uses the machine and lower service
premises of the cited notes. Lean links use `5044e0a0`.

## 1. Bound

Use [the joint experiment](Uniform2754WorkerThreeJointLoss.md#1-statement) including its
t initial reads, N = q−t further actions, f = 2^−128 and
π = 17 f² + 4·2^−272. Keep the win indicator X, U, R, S, C and L₀ of
[the signed comparison](Uniform2754WorkerThreeJointLoss.md#4-the-joint-signed-comparison). All counts on
the service below are zero off U. Use the extra tests of
§§3–4 in that very service, including its **one** indicator
η of a mark or the digest signal.

Let A count the hidden upper inputs of §3 which match.
Let H be the sum of the **upper chain fees alone**. In the
notation of the signed comparison these are part of L₀.
Let B be the union of the two exceptional events for linked
calls in [Reader links §§4–5](Uniform2754WorkerThreeReaderLinks.md#4-other-first-read-orders), on the N
actions. Write R₀ = R ∖ B. Under §2 we prove

    E A ≤ E H ≤ E L₀ ≤ E C,       Pr[B] ≤ 6 N f²,
    R₀ ⊆ {A ≥ 1},                Pr[R₀] ≤ E C.                   (1)

The last bound is stronger than (12) of the signed comparison.
In particular its construction gives

    E gap ≤ max(0, 6 N f² − bₜ) ≤ q π.                             (2)

With t = 4 it gives **gap zero** whenever q ≥ 4, since
6 N f² ≤ 3 f and b₄ > (3+1/16) f. For 1 ≤ q < 4 use
t = 1 and 6 N f² ≤ 12 f² < f/16 < b₁. Thus this choice gives
zero gap throughout. Use the suffix law for the indicated t.
There is no need to change the comparison's counters or its
literal top. The numerical receipts of that top remain separate.

## 2. Record and law hypotheses

Use [the domain and indexed coefficients](Uniform2754WorkerThreeJointLoss.md#21-the-domain-and-the-indexed-coefficients),
the physical change of base and the unfiltered draws of
[Deep read §§2–3](Uniform2754WorkerThreeDeepRead.md#2-draw-the-addresses-after-the-labels). Write a leaf address as

    a = (l, tree, i) = (l, σ_(l+1), lf_l),
    σ₀ = p,   σ₁ = p / 2^9,   σ₂ = p / 2^19,
    σ₃ = p / 2^28,              σ₄ = 0.

The four packed widths are 9,10,9,9. Hence at known layer l,
a and σ_l determine each other by
[Upper inputs §6](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits). In particular one HT0
address identifies p including its low nine bits. A **site**
of a tree means a particular nonroot heap index in that tree.

### 2.1 Required records

Use the following data, fixed before the public tape, fresh
salt starts and option table. All requirements referring to
actual histories also hold on the destination of the free
word move below.

1. For each legal a and column c there is one full chain
   X(c,0),…,X(c,T), suppressing a and writing T for T[c].
   Here X with arguments denotes a chain value.
   Use the widths, fold schedule, padding and packets of
   [Upper inputs §3.1](Uniform2754WorkerThreeUpperInputs.md#31-packet-order).
   Give each step s < T its one prescribed packet, at the
   true live input X(c,s) and the true folded operands, and
   its whole reply Z(c,s+1). The projection of this reply
   is X(c,s+1). All other packets in that step's class are
   free. Use the same records even for leaves never issued.
2. Keep the successful upper tree histories needed by
   [the issue rule](Uniform2754WorkerThreeDeepRead.md#51-a-rule-on-every-history), including HT3 whenever
   the top succeeds. Include the selected path to **every**
   leaf of each such tree, including leaves with no issue.
   At every site of such a tree the prescribed packets are
   exactly the examinations in its selection history. Include
   discarded examinations. At a double tip include both calls
   at every examined nonce. All other packets at that site
   are free. Use the actual three successive key calls
   prescribed at the selected HT3 pair as in
   [Reader links §5](Uniform2754WorkerThreeReaderLinks.md#5-when-part-of-a-path-is-prescribed).
3. For each successful tree below HT3 keep the ordered
   list of judge calls on the way to its return, through
   the accepting pair. The judge is for the leaf **one
   layer higher** whose σ is this tree number. At that
   judge address prescribe just the examined packets and
   make the others free. The carry, word and accepted
   pair are those of this history. For the judge **at HT0**
   use [the active owner record](Uniform2754WorkerThreePhysicalMenu.md#31-an-active-record)
   and its existing free cells and tests. No successful
   history is required on an inactive owner block.

Here records at one tree address must describe a single
successful invocation whenever that tree is used by a genuine
issue, including the key comparison of
[Signer visit §1](Uniform2754WorkerThreeSignerVisit.md#1-successful-issues). Their required
consistency follows on such uses from
[replay](Uniform2754WorkerThreeSignerVisit.md#62-induction-over-the-list) and Upper inputs §6. The
child tree giving a successful judge result at a is fixed by
σ_l. At l = 0 it is the owner tree at p. Thus across uses
there is one screened word D(a), when present. Its entries
determine b(c) = T[c]−D(a)[c]. There is no need to posit
a successful judge at a leaf with no such use.

For each remaining ordinary upper address require either a
fixed reply or a free cell. This may include whole unsuccessful
histories. They need no target. Require the complete partition
to have the law below and to give full replies in the addressed
format. In particular no extra prescribed cell in a successful
site or judge class may be left out of the corresponding
examinations.

### 2.2 What has to be proved about the upper law

Use the source construction of
[the comparison §2.2](Uniform2754WorkerThreeJointLoss.md#22-conditioning-for-the-quote-averaging-for-the-input-fees) with the following
factorization for the new records.

* The combined ordinary upper table must have the original
  uniform product law at fixed ρ,sk. Use the independent
  lower draws conditional on these higher data as in Deep read.
  The nonchain records, endpoints, fixed ordinary upper
  replies, masks, carries, public key and lower service data
  must leave the following **hidden sources** with their
  original product law. These sources are the group layouts
  of field coefficients and the chain words Z(c,j) for
  0 < j < T. The latter are independent uniform 256-bit
  words. Include the whole final replies Z(c,T) with
  the endpoints. Exclude from the conditioning the raw
  coefficient packets, the hidden sources themselves, the
  locations computed from them and any tables assembled
  using them. Integrate out unused randomness. In fact
  it suffices to have this product law given the independent
  data used by the answering rule apart from explicit
  openings. This includes the data for computing U and all
  decisions to allow a ticket. One may also fix the service
  tape, salt starts, fibre data and options in this calculation.
* Given the preparations, including the hidden sources,
  use independent uniform replies at all free cells, jointly
  with the lower free cells. Their positions may depend on
  the preparations. Use the single permutation of
  [Deep read §3.3](Uniform2754WorkerThreeDeepRead.md#33-one-move-of-the-free-words) on the whole union.
  Require the installed marginal, preservation of records,
  and in particular preservation of the mask **including
  predicates at unreached addresses**, as in
  [the signed comparison §4](Uniform2754WorkerThreeJointLoss.md#4-the-joint-signed-comparison). No decision
  of the answering rule can use an old free reply.
* Supply the nonchain data to that rule in the same manner
  as higher data in [Changing the base §3](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key).
  They must obey the lower invariances of
  [Deep read §4.1](Uniform2754WorkerThreeDeepRead.md#41-the-input-observer). For the projection
  of [Launch price §3.2](Uniform2754WorkerThreeLaunchPrice.md#32-data-that-may-be-used-for-a-projection) require the
  installed marginal there and the same higher facts when
  only the genuine quarter replies Vₚ change. In particular
  higher choices and the availability of the higher records
  at other tickets may be computed from the upper destination
  and independent data. No service tape or actual mask needs
  to be held fixed in this projection.

The first condition concerns an exposed collection of
variables on the **source**. The second concerns conditional
free words and the law on the **destination**. Neither is
an assertion of independence given a successful execution,
a chosen log, or the full key K used to price the reader.
These distinctions matter, for instance, if changing a free
reply changes which extensions have a successful sign.

### 2.3 The input law for a group

The original law of the coefficients in the first condition
can be read off exactly. The
[installed draw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752MachineTransfer.lean#L130-L139)
takes the uniform image under
[unpackCoefficients](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754FinalPacketFiber21.lean#L10-L23),
then a uniform member of the chosen fibre. Its
[packets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754ImagesLayout.lean#L7-L11) cover all four ranges
of σ_(l+1), including the gaps in the 10-bit field. By
[the request format](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754ImagesAddress.lean#L6-L32)
and [the actual division](Uniform2754WorkerThreeUpperInputs.md#22-groups-of-leaves) each
group uses its corresponding coordinate. For a group of
g leaves the [counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29TreeCoef.lean#L68-L74) are g+1
calls and n = 2g+1 coefficients. Put

    F = 131·2^121 − 33.

This is [the field modulus](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29TreeMul.lean#L10).
The map on a packet takes its
[first n base-F digits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29TreeDiv.lean#L23-L25).
Every vector of n such digits occurs, by choosing the
integer below Fⁿ they represent and using
[the room bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754ImagesBias.lean#L18-L23).
These choices can be made independently across the product.
So the uniform **image** is a product of uniform coefficient
vectors. No assumption of equal raw fibre sizes is used.

At offset r in the group and column c the start is evaluation
at 22r+c+1. The points are distinct, including the rows with
21 columns. By [primality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/AltField.lean#L76-L78) and
[start_wise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/AltField.lean#L112-L140) any n distinct
evaluations are uniform jointly. Fewer evaluations have the
same property by extension to n points, since even 21g ≥ n.
Therefore, given any fixed values of at most 2g distinct
starts, each **other** start has mass at most 1/F per value.
Section 3 explains why this fixed-set statement suffices
for adaptively chosen reads.

## 3. Serving and paying the hidden inputs

### 3.1 Which suffixes are open

Use the decorated reverse history of
[Lookup §3](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action) and its
[routing rule](Uniform2754WorkerThreeLookup.md#7-the-actual-choice-of-release-sets). For an ask, take the
processed sign tickets in its strict past. For a sign,
include the ticket currently supplied to the payload rule.
A ticket qualifies if present, valid, routed to an active p
and supplied with all the required higher records and
screened words there. This check uses no hidden chain
input. Use no upper opening for a missing record. Retain
the lower rules even at an inactive place.

At each qualifying ticket open all four addresses a on its
path. At a give the service X(c,b(c)) and the full replies
Z(c,j) for b(c) < j ≤ T, for every c. Thus X(c,s) is
available for s ≥ b(c). Endpoints are always available.
Availability is by index, even when two values coincide.
When b(c) = T there is no new value. The openings persist,
even on an artificial history on which the delivered option
was absent. Use the same rule with total defaults for
unreachable histories. Since the word at a is fixed, two
openings of a grant the very same suffixes.

These are restrictions on what the channel **uses** from
the preparations. They require no extra sign, tape step or
change to the lower release map. On a sign use the current
openings in [the payload table](Uniform2754WorkerThreeDeepRead.md#51-a-rule-on-every-history).
They give exactly its 86 upper marks. At a common active
issue the rule qualifies by §2 and the
[current lookup identity](Uniform2754WorkerThreeDeepRead.md#52-agreement-including-before-a-later-failed-sign). Hence the
prescribed reply is available before the delivery of the
signature. Nothing about a future issue enters the rule.

### 3.2 Public reads

Recognize the full one-block chain format at a legal
(a,c,s), 0 ≤ s < T. This includes all possible submitted
operands of that format. The header uses layer, leaf,
column and s at bits 12, 16, 28 and 33. The high bit of
the **live** operand is bit 40, its other 128 bits in
words 2 and 3. The other mask bits and words 4–7 contain
the folded pair when present. Word 1 gives the tree.
The ranges in [Upper cuts §2](Uniform2754WorkerThreeUpperCuts.md#2-step-coordinates-and-arguments) separate
the fields. At most one step and one candidate live value
are read from a packet.

On a first public read there, including a verifier read,
use the following rule.

* If the live label X(c,s) is unavailable, answer with
  the current tape word unconditionally. Count one in A
  if the submitted live value equals X(c,s), regardless
  of the other operands. This test is an observer only.
* Otherwise compare the **whole** packet with the prescribed
  packet. The other required operands are known endpoints
  and possible padding. On equality give Z(c,s+1), which
  is available because s ≥ b(c). Otherwise give the
  current tape word.

At the remaining upper first reads, use the fixed replies
of §2.1 and the current tape word on free cells. Preserve
the separate background rule at **all candidate seed
placements** in [Deep read §3.2](Uniform2754WorkerThreeDeepRead.md#32-unframed-first-reads).
In particular the raw coefficient packet is never supplied
to answer a public coefficient query. Reuse the public
cache on repeats. No private use populates that cache.

By the free word move in §2.2, on every first read a free
reply agrees with the destination. So does every given
prescribed reply. Skipping a prescribed chain reply forces
the counted equality in A. This gives agreement until the
first such event or one of the earlier service exceptions.
In particular a packet first read before the opening and
then repeated after it has already been covered at its
**first** read. The rule does not invalidate its cache entry.

### 3.3 Mean of the input count

Set m = ceil(2^64/131) / 2^185 as in
[Reader fees §5](Uniform2754WorkerThreeReaderFees.md#5-exact-rates). Charge **every**
first read of a chain step its input fee in the
[action table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752FinalPExtMeterRates.lean#L64-L91),
even if the label is available. The fee is 1/F at s = 0
(row 10) and rateC = 1/(131·2^121) + 2^−185 at s > 0
(row 9). Let H count these payments. On both rows we
still have the output test of §4.

Fix a time, and the exposed data of §2.2 including the
lower sources, options and tape. Ignore tests and the
policy in running the channel. The only other data read by
the channel are the openings of §3.1. On a hidden-input
test at s > 0, vary just Z(c,s), fixing the other independent
sources. This word was never supplied to a preceding
opening. Indeed an earlier suffix containing it would also
make X(c,s) available. Neither its physical location nor a
test on its value can affect an earlier answer while hidden.
The induction on the public prefix uses the unconditional
skip at every unavailable live input, even after an earlier
hit. Every earlier opening and response is unchanged,
including the values returned through the cache. Thus on
this fibre the choice to test this word and the candidate
are constant. The fixed candidate has probability at most
m ≤ rateC by projection of the uniform word.

For a test at s = 0 keep the other groups and the independent
chain words fixed. Partition the runs by the ordered list
of distinct starts already opened in this group and their
values. Include the empty list. Such a list uses at most
2g points, by [the signer screen](Uniform2754WorkerThreeUpperInputs.md#52-the-screen-and-count)
and the common word on repeats. A **nonempty class of
runs** of this partition is the whole fibre of the indicated
evaluations. To see this take a run in the class. Replace
the polynomial by any polynomial agreeing at those points.
Up to the test time every opening decision sees the same
prefix and the fixed exposed data. At each opening the new
evaluations it uses agree by construction. The rest of the
suffix, including any pair endpoints, is unchanged. For
all intervening reads use the preceding skip and cache
argument. This proves equality of the list and the prefix
by induction, without fixing any other evaluation.
The claim also applies when the list is empty.

Consequently on such a class a tested point and its
candidate are fixed, and the point is outside the list.
Section 2.3 gives the bound 1/F. Summing these bounds over
the disjoint choices at a time, then over times and the
exposed data, gives E A ≤ E H. This argument imposes
**no** condition of avoiding previous hits. In particular
the cost at the next step is not calculated on a set of
polynomials pruned by those hits.

### 3.4 The comparison before a first inactive issue

The new channel also meets the two prefix requirements
used in [Launch price §§3–4](Uniform2754WorkerThreeLaunchPrice.md#32-data-that-may-be-used-for-a-projection).

* Changing a still hidden lower input or either seed
  preserves the upper openings on the common service
  prefix. They use the same annotated tickets, activity,
  upper histories and words. In the case of an unreleased
  selected middle value the active record and chosen
  HT0 word are fixed by
  [Physical menu §3.2](Uniform2754WorkerThreePhysicalMenu.md#32-exactly-the-blocks-of-this-record). Thus
  the inductions paying the lower tests still apply.
* Compare supported destinations differing only in Vₚ,
  before the first issue at p in the projection argument.
  At equal prior asks and earlier issued tickets, every
  earlier opening was at some p′ ≠ p. Its activity, HT0
  word and higher words agree. A shared higher leaf may
  already be open, with the same cut. Even at p itself
  the HT0 live test uses **no** status or accepted word
  of p before an opening. The full chain on which it
  tests is reconstructed from the common installed
  coefficient and chain replies. Hence all upper input
  tests for agreement coincide. At earlier active signs
  use the current opening as above. The induction needs
  no equality of the two service tapes or of unreturned
  options at a framed read.

In particular it would be unsafe for this projection
argument to open the HT0 cut of p in advance merely
because the isolated search at p is active.

## 4. Paying outputs on these same actions

Here is a policy for the added cases. On the N actions use
the **first public occurrence** anywhere in the serviced
log of a free packet. At such a read compare the indicated
function of the current tape word with the target. Use no
mark on a repeat, at a prescribed packet or without a target.
As in [Reader fees §2](Uniform2754WorkerThreeReaderFees.md#2-objects-in-the-estimate), the observer
knows the preparations, including the hidden labels and
free positions. The channel cannot use the observer's answers.

| Packet | Target | Row |
|---|---|---:|
| Chain step | Its own X(c,s+1), projection with 121 low bits | 10 or 9 |
| HT join or single tip | Selected value at its site, projection with 120 low bits | 4 |
| Judge at l > 0 | Fixed carry and selected word for that a | 5 |
| Double tip, first stage | Save one slot | 11 |
| Double tip, second stage | Selected value at its site, projection with 119 low bits | 12 |
| Key, first and second stages | Save one slot at each | 11 |
| Key, last stage | Residue for the fixed public key | 13 |

In the last four rows apply the link rule below. At a first
chain read charge §3.3 also on the prescribed branch.
The three chain, join and tip projections use the independent
third limb reduced modulo 131 together with the stated low bits. Their incidences are bounded respectively by
m, 2m and 4m. Use one tip target over **all** its nonces.
By [Upper cuts §5](Uniform2754WorkerThreeUpperCuts.md#5-from-rank-to-the-incoming-pair) the judge test
costs 128070/2^144, exactly
[the constant](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29JointWord.lean#L14)
in row 5. At HT0 keep the draw test of
[Physical menu §5.1](Uniform2754WorkerThreePhysicalMenu.md#51-one-test-at-a-first-read).

The classes are disjoint. In addition to the chain fields
of §3.2, use the headers of
[Selection §3.1](Uniform2754WorkerThreeSelection.md#31-leaves-and-joins) and
[Reader links §3.2](Uniform2754WorkerThreeReaderLinks.md#32-the-two-concrete-families). In particular
the key merge has height 8 at layer 3, above every nonroot
join there. For draws take the judge layer from bits 8–11
and the leaf from bit 12 onwards on the actual format of
[Upper verifier trace §3](Uniform2754WorkerThreeUpperTrace.md#3-draw-sibling-and-coverage). Distinguish
it from bit 12 of a chain header. Thus no HT0 test here
recharges an owner packet. All these forms are unframed.

For a linked path save at **each** free first nonterminal
read. Spend r slots at a free first terminal read only
if there is a chain of strictly earlier ordered free
first reads reaching that address, with r = 2 or 3 stages
in all and the saved count at least r−1. Use the actual
query and history in the snapshot. At any other terminal
read spend one slot with zero fee and no mark. The
[disjoint chain argument](Uniform2754WorkerThreeReaderLinks.md#31-which-actions-count) gives
enough savings on every actual ordered path, since each
nonterminal first read determines its successor uniquely.
This includes the case of several witnesses pointing to
one terminal. At arbitrary snapshots the explicit count
test enforces the budget even without that argument.

The bound at the last key call is 5 f + 6 f² by the residue
count of Reader links §3.2. It fits row 13. Indeed for
W = 2^128 and M = floor(W/5) = (W−1)/5,

    (1+1/(2W))/M − (5/W + 6/W²) = (3W+12)/(2 W² (W−1)) > 0.

Also 4m ≤ 2 rateM in row 12. All these rows are valid
by [actionTable2752_valid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752FinalPExtMeterRates.lean#L71-L91).
Take constant auxiliary policy memory and the existing
lower policy on its actions. On an unused present action
and every framed or sign action take row 0. On a missing
observation use row 11 with no mark. Thus on a digest action
no slot is saved. These choices satisfy both idle fields of
[ExtPolicy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752FinalPExtMeterBaseB.lean#L47-L75), including on
inconsistent inputs. The budget variable itself carries
the savings. Combine marks **once** by
[finalPayExt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752FinalPExtMeterBaseB.lean#L83-L89).
Use [the t prefix](Uniform2754WorkerThreeJointLoss.md#32-a-prefix-of-the-pricing-tree) without change.

For the other orders take B to include every terminal match
on a free linked path out of order, and any free nonterminal
first reply equal to the corresponding prescribed intermediate
at that same site and stage (including nonce). The latter
costs at most N f², since there is at most one such 256-bit
word at a read. For the former the
[ordered-index count](Uniform2754WorkerThreeReaderLinks.md#4-other-first-read-orders) gives at most

    N(N−1)/2 · f² · (4m + 3(5f + 6f²)) ≤ 5 N f².

These calculations apply at fixed preparations on the
suffix, before conditioning on X or the final choice of
path. The inspected free replies are its very tape words.
This proves the bound for B also when N = 0. Off B and marks,
[the prescribed path argument](Uniform2754WorkerThreeReaderLinks.md#5-when-part-of-a-path-is-prescribed) now
identifies the key pair and identifies a double tip's first
packet when its selected value is matched.

## 5. From a matching endpoint to an issue

Work on R₀ with A = 0 for the upper input count.
In particular X = 1 gives a counted win passing `All`,
hence a **successful physical verifier** on the submitted
message and buffer. Use
[Read and Bind of Accepted bytes §1](Uniform2754WorkerThreeBytes.md#1-two-statements-to-use-in-descent) and
[the verifier trace of Upper trace §1](Uniform2754WorkerThreeUpperTrace.md#1-statement)
on the same destination table.

First synchronize the histories.
The public key and argument token are common by
[Signer visit §§1–2](Uniform2754WorkerThreeSignerVisit.md#1-successful-issues) on `All`. At
each ordinary read apply §3.2 and the lower first-read
rules, since S = 0 excludes all the other input hits.
Framed answers agree by the fibre identity. At an active
issue apply §3.1 and Deep read §5.2. A first inactive
issuing sign would give I in S by
[Launch price §3.1](Uniform2754WorkerThreeLaunchPrice.md#31-which-witnesses-are-needed) with the
additional input events A excluded. The initial and
per-sign asks fit by [the call floors](Uniform2754WorkerThreeJointLoss.md#31-room-on-counted-wins).
By induction every sign command on this path is an actual
active issue, with its true lookup. The comparison continues
through all verifier reads. This excludes the first
disagreement of case 1 here.

### 5.1 A chain implication at every submitted step

Return to the first public read of the packet at any
submitted step (a,c,s). If the projected reply is
X(c,s+1), the packet must be the prescribed one.
Otherwise it was free, and its reply at that first read
would give the chain mark of §4, contrary to S = 0.
At a prescribed packet the live input is X(c,s). Since
A = 0, this label was already available at that first
read. In particular a had an earlier opening and s ≥ b(c).
This holds for the full packet including the folded pair.
It also holds if the first read preceded verification by
many issues. Releasing a value later would not annul a
count in A.

Now suppose the ordered last three endpoints agree with
those of the chain record at a. The successful verifier
passes the wide test by
[Upper verifier trace §§3–4](Uniform2754WorkerThreeUpperTrace.md#3-draw-sibling-and-coverage).
Write P for its plain length and m₀ = ceil(P/2).
By [the last slot](Uniform2754WorkerThreeUpperCuts.md#4-which-endpoints-become-known), covering m₀+2
requires an actual step in one of columns P+6 through P+8
at reverse index zero. This is s = T[c]−1. Its result is
one of the three known endpoints. The preceding implication
forces an earlier opening of a. This argument uses **no
chosen D at an unopened leaf**. It works before knowing
that there is any successful lower tree for this leaf.

By the induction at the start of §5 every processed sign
here is an actual active issue. By
[the lookup and path identity](Uniform2754WorkerThreeDeepRead.md#52-agreement-including-before-a-later-failed-sign)
the earlier ticket that opened a therefore issued through
this very leaf. We now have its screened D(a) and the
correct record by §2.1. In the column c just used, A = 0
forces b(c) ≤ T[c]−1 at that first read, hence D(a)[c] ≥ 1.
For the other steps use the same implication.
In particular a submitted step at b(c)−1 with the selected
live input is impossible **even if its folded operands
differ**. At first use the live input there is hidden,
since every opening of a uses this same b. Its equality
alone would count in A.

For clarity, start at a known endpoint and descend to
the larger of the two cuts. Equality of each result gives
the same input packet by the first implication, hence
the same preceding value and both folded operands where
applicable. Going below b would use the excluded step.
Thus the submitted digit is at most the selected one.
The last slot gives endpoints P+4,P+5. Slots m₀ and m₀+1
then give P through P+3, and the remaining slots give all
plain endpoints. This is the order proved in
[Upper cuts §§3–4](Uniform2754WorkerThreeUpperCuts.md#3-backwards-at-one-known-endpoint), including padding.
The two valid digit sums agree, so all digit inequalities
are equalities. This recovers every cut literal, even a
literal with no outgoing step.

### 5.2 Descent through the four trees

Start with the three key calls of
[Upper verifier trace §7](Uniform2754WorkerThreeUpperTrace.md#7-root-and-exit). Their
terminal equality against the public key supplies the
residue test of §4. The selected key calls exist because
`All` supplies an honest successful sign, even if the
player made no signing request. Off B and marks the ordered
pair is the HT3 pair, so the opposite operand for the
argument mark agrees. The side is [lf₃ ≥ 256], also on
the short branch. The opposite quotient and token agree by
[Accepted bytes §4.3](Uniform2754WorkerThreeBytes.md#43-opposite-top-node).

Suppose we know the selected ordered root pair for the
tree at l and have identified the verifier pair there.
For l = 3 this is the pair just proved. For the next
iterations it will be the incoming pair from the judge
at the preceding layer.

1. Choose the side indicated by the submitted leaf.
   The address and side calculation of
   [Signer slots §4.1](Uniform2754WorkerThreeSignerSlots.md#41-the-address-and-side) is the
   reverse of [the verifier climb](Uniform2754WorkerThreeUpperTrace.md#6-parents-and-the-next-input).
   At each nonroot parent the submitted result is the
   selected node value. By §4 a free packet would mark.
   A prescribed packet therefore gave this result at
   that very site. The [selection lemma](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part)
   identifies the selected entry among all examinations.
   Its request gives both children in order. In detail the
   first height is e = 0 on a long path and 1 on a short
   path. At upward turn j the local index is the adjusted
   leaf index divided by 2^(j+1), at height e+j. These
   are the same fields as in Selection §3.1. This induction
   fixes all ordinary siblings and the opposite tip value,
   hence the carry modulo the layer's carry count.
2. At the tip use the same argument for one call, or the
   double implication in §4 and Selection §6 for two calls.
   In the latter case the prescribed first packet at that
   nonce gives its own prescribed successor. The selected
   terminal value singles out the selected entry. Thus in
   either case the nonce and the entire ordered last triple
   agree by [the tip format](Uniform2754WorkerThreeUpperTrace.md#5-leaf-and-nonce).
3. Apply §5.1. We get a genuine issue through this a and
   equality of the submitted digits and marks. By
   [the sibling inversion](Uniform2754WorkerThreeBytes.md#42-four-leaf-siblings) the submitted
   draw has exactly the carry just identified, also the
   carry used by that issue. Rank inversion gives the
   selected rank, so the same answer would be accepted
   by the signer's strict judge. A free packet at this
   address would mark, at HT0 using the active test.
   A prescribed one belongs to the single successful
   history for this judge. Its first accepting offer
   ends that history by [Selection §5](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root).
   Thus the packet is the selected packet. This is the
   distinction in Upper cuts §5 between identifying a
   rank and identifying the packet. Its four operand
   words recover the ordered pair in full.
4. For l > 0 this last pair is the selected root pair
   of the tree at l−1, at tree number σ_l. The issue
   just found supplies precisely such a successful tree,
   even if it uses a **different leaf** there. By §2.1
   the whole selected tree is available. Continue at the
   submitted leaf.

At l = 0 the issue forced in step 3 has this very p.
It gives an active place, the incoming carry tₚ and the
accepted word of its physical search. All four addresses
are clear, namely the HT2, HT1 and HT0 tree addresses
(top, suffix and branch) and the owner address (leaf).
This follows by [compatibility](Uniform2754WorkerThreeJointLoss.md#21-the-domain-and-the-indexed-coefficients) applied
to that issue. This establishes case 2 without a bound
on the probability that a uniformly chosen place is
inactive. In particular no selected path through a failed
owner search was used.

### 5.3 The signed fields

The preceding descent has recovered the upper marks
F48–F133, nonces F134–F137, the opposite top operand for
F139, the four leaf siblings for F140–F143 and all ordinary
upper siblings among F144–F179. For a common p these are
the data of **every** issue there, by
[the repeated-visit identity](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits),
the common owner record and
[the sibling slots](Uniform2754WorkerThreeSignerSlots.md#42-three-kinds-of-write). Earlier issues
used in the induction need not have been of the submitted
message. The issue in the signed case of
[Issue log §6.1](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication) is at the same
message and salt. It therefore has the same digest, p and
profile, so these upper fields agree with that specific
issue. Here cuts enter premise 4 of Issue log §6.1
through the **marks**. By
[Signer slots §5](Uniform2754WorkerThreeSignerSlots.md#5-remaining-fields) the wire entry
at a column is the full value X(c,T−D[c]). The cut is
its index. It contributes no extra field or quotient.
Section 5.1 proves both the equality of the indices and
the full 129-bit literal equality there. This establishes
case 3.

### 5.4 One processed core and one digest

Use b for the digest core of Deep read §6, c for the core
of [Issue log §6](Uniform2754WorkerThreeIssueLog.md#6-which-log-entries-the-core-records) and z for the
submitted buffer. In this subsection A_msg denotes the
256-bit digest, distinct from the count A. With H_dst
the destination hash, put

    x = z mod 2^92,              A_msg = H_dst(msg x m).

Use the same starts, option table and posted walk length
in both annotations. This is allowed on `All` by
[the walk identity](Uniform2754WorkerThreeIssueLog.md#53-using-the-posted-walk-unchanged). Compare the
physical event list with the translated session through
the last verifier read. Delete only the added asks at
j† and j⋆, retaining any original asks at those addresses.
The cores agree after every corresponding prefix. Both
start at `emptyCore`. Each added ask has no frame and
leaves the digest core fixed. For an original event use
[tickAsk and tickSign](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754TransportBottomDriverTrace.lean#L73-L102).

* At an unframed read the core is unchanged. At a framed
  read the branch invokes `askHash` in both annotations,
  **also on a cache hit**. The cache affects the delivered
  word only.
* Each sign has both allowances by the count and processes
  the same `askSign`, also at a repeated message. The
  opening is the synchronized lookup by
  [askSign_ok](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29ColumnSync.lean#L35-L43). The decoder
  of the internal payload changes no core operation.

This induction identifies the tracked core by
[Lookup §4.2](Uniform2754WorkerThreeLookup.md#42-which-opening-the-reader-actually-receives). Stopping makes no new
event. In particular b = c for the terminal annotations,
and b.sd = c.sd even if using the reward copy with
`otherBad` reset. This is equality of lists, including
repeated digests from distinct messages.

Read gives x and the actual message request. By
[frame_msg](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29ColumnMessage.lean#L38-L49) that request
is framed at (x,m) and it was **processed** by the
preceding induction. Its full reply is A_msg by §5,
including on reuse. Thus g of Deep read §6 as a digest
integer is [numberOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29ColumnClassify.lean#L13) A_msg
= A_msg.toFin. By the opposite operand and the four
clear tests, [the decoder identity](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table)
returns that same whole g. It follows that
[Deep read §6](Uniform2754WorkerThreeDeepRead.md#6-consequence-for-verification) gives precisely

    Scan2754P.event Π c.sd A_msg.toFin.

This is the [event](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754FinalPEvent.lean#L40-L46) of
premise 3 of Issue log §6.1.

In the signed case it also gives the remaining fields
of §5.3. Apply Issue log §6.1 and
[the packing implication](Uniform2754WorkerThreeSignerSlots.md#7-use-for-binding-a-log-entry). Either
the submitted bytes occur in the actual signing log or
the signal holds at this core. The first is excluded by
X = 1 and the second by S = 0. This proves R₀ ⊆ {A ≥ 1}.

## 6. The credits and the two averages

These are the dependencies of (6)–(9) of
[the signed comparison](Uniform2754WorkerThreeJointLoss.md#4-the-joint-signed-comparison) for this
service. Call its lower H and T respectively Hₗ and Tₛ.

**Suffix payment.** Charge these fees on the very actions
counted, even on a prescribed read that skips its reply.
A live input test always charges its fee whether it hits
or misses. For v use ceil(2^64/135) / 2^185.

| Live action | Fee at least | Policy |
|---|---:|---|
| Ordinary deep or quarter | m | Row 2 or 9 |
| Deep guard input | v | Row 8 |
| Low 128-bit deep input | f | Row 7 |
| Seed guess, including the bottom seed | f | Row 6 |
| Middle | γ′ | (1, γ′, m) |
| j⋆, even on reuse | f | Row 6 |
| Upper chain | §3.3 | Row 10 or 9 |

Keep the corresponding output tests on free first reads
even if an input is available. Use the same row there,
or set just its fee to zero when no input is live.
At an owner root or join use row 3, at its judge row 5.
Here γ = m/(1−24m) and γ′ = (1+2^−60)γ. Row 1 alone pays only
[γ](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2754TransportBottomDriverProbe.lean#L13-L19). Use the indicated larger
one-slot rate, valid by
[Physical menu §5.1](Uniform2754WorkerThreePhysicalMenu.md#51-one-test-at-a-first-read) and the
[rate definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752FinalPExtMeterRates.lean#L37-L41).
This is permitted by `ExtPolicy.valid`. The table and §4
specify one choice per action. Therefore pointwise

    L₀ = Tₛ − Hₗ − γ′ Z − f D⋆ ≥ H ≥ 0,       C ≥ L₀.              (3)

The last inequality follows since S is a nonnegative
integer and X is an indicator. This proves the credit
claims of (1). From (1) we have Pr[R] ≤ E C + 6 N f².
Substitution in the scalar formula for G proves (2),
using bₜ > 0 and 6 N f² ≤ q π.

**Source.** In §2.2 require the original upper table law
conditional on ρ,sk before any free moves. Write x for the
normalized source in the signed comparison §2.2, including
the independent overwritten coordinates. For any fixed
r,k,y of the indicated types its mass is

    Pr[ρ=r, sk=k, x=y] = nu(r) · 1/|SecretKey| · (2^−256)^|D|.     (4)

Indeed the additional coefficient entries and the unused
originals at the installed positions are independent uniforms.
The 164+92 salt fields and the message placeholders give
uniforms. The successive placements of
[Deep read §2.2](Uniform2754WorkerThreeDeepRead.md#22-one-independent-reduction-at-every-deep-location) give one factor per
deep cell. At fixed higher data and deep bank, summing over
the true statuses and conditional records restores product
measure on the normalized blocks by
[Physical menu §3](Uniform2754WorkerThreePhysicalMenu.md#3-the-law-of-one-block). The base change
is a bijection even at this fixed bank. Remaining cells
use the original upper law and background. Summing out
the extra coordinates of D⁺ gives (4), exactly
[avgKeys](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752MaskAverage.lean#L29-L34) at
[nu](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Uniform2752MaskAverage.lean#L80-L82) and
[original D](https://github.com/bramcohen/shrincsplus-ring-golf/blob/5044e0a074d3d18736c66ed6bc78eb693dec6baa/src/Alias29ColumnReseed.lean#L15-L19).
In particular the law assumption on the new upper records
cannot be replaced by just the correct marginal of each
separate reply.

**Live inputs.** U = usable(productFail L W K) is a
function of the smaller key of the signed comparison
§2.2. The indexed upper predicates determine the first
three rows and owner status together with their clearance
determines the fourth. Thus 1[U] can be inserted inside
both conditional estimates
[Deep read §4.1](Uniform2754WorkerThreeDeepRead.md#41-the-input-observer) and
[Physical menu §4.2](Uniform2754WorkerThreePhysicalMenu.md#42-middle-calls). With §3.4
these give E A₀ ≤ E Hₗ and E M ≤ γ E Z, precisely (6).
For the additional input estimate of §3.3 use its own
conditioning, which still determines U.

**Projection.** The law in
[Nonce risk (1)](Uniform2754WorkerThreeNonceRisk.md#1-statement) is the installed
**destination** law with Vₚ removed from the conditioning.
At fixed deep bank the base change maps this fibre bijectively
to its zero-base version. The projection in
[Launch price §3.3](Uniform2754WorkerThreeLaunchPrice.md#33-an-event-determined-without-vₚ) takes existence
over supported extensions. It need not preserve (4)
conditional on a particular projection. Let J count its
projected markers. With C₀ = 119808, the nonce bound and
[the pointwise transfer](Uniform2754WorkerThreeLaunchPrice.md#4-transfer-to-the-serviced-path) give

    E I ≤ 2^−1500 + C₀ f E J,
    1[U] C₀ J ≤ D⋆ + C₀ M,       J ≤ 26 · 2^40.

The first line uses the destination marginal. The second
holds on the **actual joint draw**, using §3.4. Average
there. By (4) its unusable part has mass exactly
ε = Pr_avgKeys[¬U]. Thus

    E I ≤ f E D⋆ + C₀ f E M + 2^−1500 + 3115008 · 2^40 f ε.

This is (7), with the original δ. As C₀ f ≤ 2^−60,
adding the lower input counts gives (8) with the paid γ′.
No uniform distribution over witnesses of a projection
has been used.

## 7. Reproduction

From `docs/reduction` in a checkout with the pin available,
run the [finite check](scripts/Uniform2754WorkerThreeIssuedLeaves.py)
with Python 3.11 or later and assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeIssuedLeaves.py
```

It checks the 14 rows and raised middle rate, the strict
zero-gap margins, 2,428 leaf paths with 20,284 parent
turns, the last slot and 203,743 pairs of column digits.
A small polynomial model checks 5,602 adaptive opening
fibres, including the empty lists. A separate cache model
checks 314,928 histories, including an opening between a
first read and its reuse. A check of the two helper list
descriptions covers 21,952 annotations, including 8,128
cached final frames. The two marginal examples are
those of the signed comparison. The examples do not prove
the upper law of §2.2 or run the machine.
