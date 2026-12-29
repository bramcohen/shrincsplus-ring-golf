# The player residual at 2,752 bytes

## 1. Statement

Use the joint experiment of [Reader top §§1–3](ReaderTop2752.md)
with a fixed adversary and budget in the reader range. This R is the
disjunction inside the player sum, distinct from the uniform reader
witness of [End to end](EndToEnd2752.md). Put f = 2⁻¹²⁸, N = Q−6,
C = 119808, B = 26 C and ε = Pr[unusable]. Denote the launch event
by I, exceptional linked orders by L, serviced middle hit count by M
and all asks at the reserved address by D⋆. These vanish off usability.
With the guarded instantiation below, on the full sample space,

    1_R ≤ 1_I + 1_L,
    E 1_R ≤ f E D⋆ + C f E M + 2⁻¹⁵⁰⁰ + B·2⁴⁰ f ε + 6 N f².

Equivalently on an equiprobable expansion of size W multiply the
second line by W and replace each expectation by its sum divided
by W. Use the original weights for a general finite law. There is
no division by the mass of retained samples. The first line does
not hold for arbitrary residual predicates. In particular a raw
failure of upper identification on a path already paying a mark
must not enter R again.

## 2. Choosing the four predicates

For the launch estimate use the full installed destination marginal
of [Reader top §2](ReaderTop2752.md), including the secret, the
capped player's coins and the upper reconstruction data of
[Upper law §5.3](Uniform2754WorkerThreeUpperLaw.md). A comparison
of win probabilities alone would not give the projection law used
in §4. A usable subcoupling suffices if its destination submeasure
is dominated by that same joint marginal. Complete it by the
nonnegative remainder of mass ε and mark the remainder unusable.
No service data are needed there.

Use Keep including usability and destination All. Assume the counted
win and actual capped execution agree on positive retained weight.
Use the enlarged service with N slots, including the B inserted asks
per sign, the actual framed answers, the upper rule of
[Issued leaves §3](Uniform2754WorkerThreeIssuedLeaves.md) and the
single free-word move. Use the same records to answer signs and to
decode the terminal verification. All event symbols below refer to
one sample. Let

    G = Keep ∧ positive real weight ∧ ¬IGen ∧ no indexed input,
    V = G ∧ agreement at every prefix through N
          ∧ no serviced input ∧ no output mark.

The indexed input includes the hidden upper hit A. Use the full
nonseed tested union, including hits that would leave a reply
unchanged. In particular the absence of indexed inputs in G
already excludes deep, quarter, middle and upper hits. The separate
serviced input in V allows the DescentK disjunction to be used
literally. At genuine seed reads use gen_list on the common prefix.
The first-use snapshot is before the response.

Here is one precise choice for the four arguments, with the order
of the disjunction in [PlayerPathKeepG](../../src/Uniform2752PlayerPathKeepG.lean).

| Argument | Predicate |
|---|---|
| FirstInactiveIssue | I of Launch price §3.1 including the upper exclusions |
| HigherUnavailable | False |
| InactiveVerify | False |
| UpperFail | I ∨ L, with L from Issued leaves §4 |

These are covers in implications. DescentK does not exclude I.
Including I in UpperFail avoids assuming that agreement at an
inactive issue is impossible. By idempotence R is exactly I ∪ L,
with a single indicator even if both predicates hold. This
choice imposes no claim about activity of arbitrary verifier
places.

### The sign branch

Use [SignSplitKG](PlayerGuards2752.md#3-payment-with-the-fourth-guard)
in the variant with IGen removed before RSign. An active sign at
an agreed prefix on G has its upper data. Indeed the compatible
failure sets identify the first present opening by the completed
scan, including bitmap skips and retries. The walk for a cached
message uses the same opening. The current ticket opens this
leaf's suffix starting at the selected cut in each column.
The newly merged grants therefore contain the cuts themselves,
including a zero-length verification suffix. The higher siblings,
accepted digits and nonces are in the reached records. The HT0
accepted word comes from this active search. Earlier paired
replies, where needed, are recovered from their own first
occurrences. This is the current-ticket rule, with no advance
opening of a merely active place. Apply the last-writer argument
of [Player inputs §4](PlayerInputs2752.md#4-signsplit). It gives
the same present payload and hence equal next states.

Thus a differing sign has an inactive issuing sign through that
command. Equal histories before the command identify previous
real replies and grants, since each nonterminal command prepends
exactly one entry. Take the earliest inactive sign. With a,v,r
the actual player asks, verification reads and signs, the call
floors of [Launch price §2](Uniform2754WorkerThreeLaunchPrice.md)
give

    a + v + (B+1)r ≤ Q − 380724 − 102178r < N.

Here 3217187 = 380724 + 2·512·21·53 + 992·22·42 + 780143.
The last term counts the final deep fill. The earlier terms
count distinct executed phases even on a repeated sign. The B
inserted reads at integer 255 preserve the original continuation,
are silent in the core and consume actual suffix slots. They
finish before this sign. By G there is no prior tested input
including a genuine seed guess. Thus the earlier original history,
the present command and the final issuing place witness I exactly
as in [the priced inclusion](PlayerInputs2752.md#from-an-earliest-inactive-issue-to-the-priced-event).
This proves the sign split without a higher residual.

### The verification branch

On DescentK first use its serviced input and output disjuncts
if present. Otherwise V holds. If I or L occurs use UpperFail.
On the complement every actual sign was active by the earliest
issue argument, which needs no discrepancy at the chosen command.
The recorded grants agree with the signed tickets. In particular
there is no processed inactive ticket being used as an opening.

The three key calls identify the ordered top pair off L and
marks by §5 below. At each selected nonroot join a free match
would mark. An examined match identifies the selected entry at
that site and both ordered children by
[Selection §6](Uniform2754WorkerThreeSelection.md). Descend to
the tip, using §5 for a double tip. This identifies the nonce
and last triple. At this point the leaf need not yet be known
to have an opening.

By [Issued leaves §5.1](Uniform2754WorkerThreeIssuedLeaves.md)
the last slot of wide coverage forces a final chain step in
one of the last three columns. At its own first read a free
endpoint match marks. At a prescribed match the genuine live
input would hit A if hidden. Hence this leaf was already open
by an earlier processed active issue. Now use its screened word.
Working backwards, the same argument recovers each step down
to the opened cut. Crossing below the cut would guess a hidden
live input even if a folded operand differed. The last slot recovers endpoints P+4 and P+5,
then slots ceil(P/2) and ceil(P/2)+1 recover P through P+3,
then the remaining slots give the plain endpoints, with P the
plain length. The digit-sum
constraint forces equality of the cuts, since no column can
run farther and both sums are the prescribed sum. This gives
the judge input with the actual carry from the opposite sibling.
A free successful match marks, and among examined offers the
first acceptance stops the search. Thus the selected packet
supplies the next ordered pair. Apply this successively at
HT3, HT2, HT1 and HT0. At HT0 the earlier opening is at the
submitted place, so that place is active. The four successful
addresses are clear, and the opposite top operand supplies
the argument token. This proves the upper identification
needed by [Player inputs §1](PlayerInputs2752.md#1-descent).
Its conclusion is the requested digest event on this same log.
Binding or the scan signal is a later step outside R.

## 3. The physical prefix needed for the launch bound

Fix a packed place p and delete only Vₚ, the five full nonce
answers at each of its 4n genuine quarter sites, from the
installed destination coordinates. Their addresses are fixed
by the deep bank. Retain the independent player coins and
the independent exterior of [Launch price §3.2](Uniform2754WorkerThreeLaunchPrice.md).
Never freeze the realized status at p, the options, the service
tape, or the preparations indexed by those answers. Let Pₚ(z)
mean that some supported sample in Iₚ has this projection of z.
There is no usability or All test on z in Pₚ.

For each such witness its designated visit is the first owner
launch at p. An earlier completed launch there would have the
same successful status. Within that sign it would end the scan.
In an earlier sign it would give an earlier inactive issue.
All ensures that the signs used in this argument complete.
Internal calls before the launch marker at PC 7164 avoid Vₚ by
[Nonce risk §5](Uniform2754WorkerThreeNonceRisk.md). A prior
public read there would at its first occurrence have no earlier
ticket at p, hence no released row-two zero there. Its left
operand would hit the missing-child test, including at an
unexamined nonce. Thus no request before this marker sees a
deleted word.

Induct on the actual computation with z substituted. At each
request before the marker its answer is unchanged, so the next
instruction, public continuation and earlier issued payloads
are unchanged. The marker is at the same sign and among its
first 26 launches. Stop there. This proves simultaneously for
all projected witnesses that their markers occur in the one
actual capped execution at z. Each ordinal identifies one place.
The cap of 2^40 signs applies also on the unusable remainder.
Writing K(z) = ∑ₚ 1[Pₚ(z)] gives K ≤ 26·2^40.

Now let z come from a usable sample. Compare its own serviced
prefix to the physical prefix just recovered, up to the start
of the designated sign. Use the projected witness only to know
which prior hits were absent and which earlier signs issued.
The following checks justify transferring those exclusions.

* The upper records and failure data are reconstructed from
  the common upper destination, independent exterior and secret
  by Upper law §5.3. Before an issue at p, all opened tickets
  are elsewhere. Shared higher leaves have the same cuts.
  Even at p the live upper comparison uses the common full
  chain and earlier grants, without consulting a future HT0
  opening. Hence A agrees. Earlier active issues use their
  current grants and the prefix sign argument, even if a
  subsequent invocation at z fails.
* Framed reads give the entire physical reply by the supported
  fibre identity. The two samples need not agree on unreturned
  lookup options. Earlier issued tickets suffice for the
  grants. Repeated reads use their own first reply.
* At an unframed first read, deep labels, the first missing
  side and candidate seed tests agree by the common bank,
  secret and earlier tickets. This covers quarter pairs at p.
  Other places reconstruct the same examined records, exclusion
  sets and middle tests from their untouched blocks. Only the
  middle test at p may change.
* If this test hits, stop at that serviced slot. Otherwise
  first-read agreement holds on the new sample's own exchange,
  regardless of whether the query changed prescription status.
  The same continuation follows. Each inserted read has the
  common background answer. Count slots on this enlarged path.

Thus for each Pₚ on this one sample either all B inserted reads
of the designated sign have occurred, or a middle hit at p
has occurred. Distinct reached signs use disjoint B intervals
and a sign accounts for at most 26 places. Distinct remaining
places require distinct hit slots because the packet identifies
p. Consequently

    K ≤ 26 D⋆/B + M  on usability.

## 4. Integrating the projection

At the actual first inactive issuing place a successful search
has repeated examined labels, hence a repeat on the full lists.
The witness itself gives Pₚ. By [Nonce risk §1](Uniform2754WorkerThreeNonceRisk.md)
outside a single bad set of mass at most 2⁻¹⁵⁰⁰, the conditional
repeat probability with Vₚ omitted is at most C f. The bad set
is measurable without those words. Integrate against Pₚ and
sum over p, paying the bad set once. Section 3 gives

    E 1_I ≤ 2⁻¹⁵⁰⁰ + C f E K
          ≤ 2⁻¹⁵⁰⁰ + f E D⋆ + C f E M + B·2^40 f ε.

This is where the unconditional marker bound on the remainder
is needed. No win, usability or fixed service tape is imposed
in the conditional repeat estimate.

## 5. Linked exceptions and the sum

Use [Reader links §§3–5](Uniform2754WorkerThreeReaderLinks.md).
For each usable preparation before the suffix tape, include in L

* a free nonterminal first response equal to the prescribed
  intermediate at its own site, stage and nonce, when present,
* a terminal match on an entirely free linked path whose stages
  have first occurrences out of order.

The first costs at most N f² since the full word is fresh and
there is at most one specified 256-bit target. Outside this
case a free stage forces its successor free because the successor
address recovers the full intermediate. An entirely free path
with increasing first indices has its terminal tested. Indeed
distinct spending terminals cannot share a saving predecessor
since each predecessor determines a unique successor and stage.
The same argument for each prefix leaves enough saved slots
when the terminal is reached. Thus off L and marks a key match
starts on the selected ordered pair, and a matched double tip
starts on an examined triple at its nonce.

For the second cost let h₂ = 4m and h₃ = 5f+6f² be the
terminal probability bounds of Issued leaves §4. A link to a
specified earlier address costs at most f². A terminal match
at one specified address in any later interval costs at most
hᵣ, by summing the predictable indicators of its first read,
whose sum is at most one. This avoids a third time factor.

For the two stages in order u,v the exception v<u costs
h₂ f² per time pair. For three stages u,v,w, if w<v forget
u and pay h₃ f² per pair. For v<u<w fix v,u and charge the
link at u and then the later match at the successor of v.
For v<w<u first charge the match at that successor before u,
then the link at u. Both cost h₃ f² per pair. A time pair
determines the tested addresses adaptively, so no multiplicity
for leaves is needed. Therefore

    E 1_L ≤ N f² + N(N−1)/2 · f² (h₂ + 3h₃) ≤ 6 N f²,

using h₂+3h₃ < 20f and N f ≤ 1/2. The estimate is made before
selecting a successful path. Combine with §4 by the indicator
union bound. This proves §1.

For the finite-sum interface use the full weights also on the
right. Combining **only** the M and R terms gives

    E(M + 1_R) ≤ f E D⋆ + (1+C f) E M + δ + 6 N f²
               ≤ f E D⋆ + γ′ E Z + δ + 6 N f²,

where δ = 2⁻¹⁵⁰⁰ + B·2^40 f ε, E M ≤ γ E Z and C f ≤ 2⁻⁶⁰.
The D⋆ fee and the middle increment are now spent. Seed hits
and hidden upper hits remain in their own input accounts.
This argument bounds R separately because its four arguments
were chosen above. It does not promote a bound on a union to
a bound on a sum of overlapping events.

The physical hypotheses still required for formal use are the
joint marginal and reconstruction of §2, the issuing floor and
record and grant identities on successful prefixes, fresh slot
and prescription laws for the actual enlarged service, and the
conditional repeat estimate. The proof uses the cited paper
results for these. No Lean realization of them is claimed here.

## 6. Lean wiring for the finite sum

At the player interface use the namespace
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`.
[pay_cases_keep_g](../../src/Uniform2752PlayerPathKeepG.lean)
binds the four arguments as functions of ω,a,s. Its R is a
local let. The physical events and their aggregate counts below
need definitions at the application site. The names in the
left column are proposed local names, with z abbreviating
(ω,a,s). Use [ind](../../src/Uniform2752PlayerPathPay.lean)
with rational values.

| Local term | Definition and existing Lean inputs |
|---|---|
| launchI z | Usable, retained counted win and an earliest inactive actual sign satisfying the common enlarged prefix, B asks and prior input exclusions of §2. Use as FirstInactiveIssue. The actual visit and inactive predicate must come from the physical trace. |
| linkedL z | Usable and either event of §5, using the actual free first reads. Use launchI z ∨ linkedL z as UpperFail. The linked address, successor and prescription records are physical inputs. A mark alone does not define linkedL. |
| starCount z | ∑ i : Fin N, ind (Usable z ∧ Star z i). Star means an ask at query ⟨0, BitVec.ofNat 512 255⟩, repeats included. |
| middleCount z | ∑ i : Fin N, ind (Usable z ∧ Mid z i), with Mid below. |
| launchDelta ε | (1 : ℚ) / 2^1500 + 3115008 * 2^40 * Short2755.Windows.floorQ * ε. Here ε is the full mass of unusable draws. |

Use the following slot predicates, with p,t,x,md,hid taken at z
and md the active middle record. The first is D⋆'s summand,
the second M's. The same predicates work for an enlarged upper
service with unchanged middle decoding.

    Ask i q es := ∃ k rel,
      Run p t x i.val = ((Raw.ask q k, es), rel)
    Star z i := ∃ es, Ask i ⟨0, BitVec.ofNat 512 255⟩ es
    Mid z i := ∃ q es r, Ask i q es ∧ cached q es = none ∧
      md.decode q = some r ∧ md.Hit hid es r

Use [Run](../../src/Uniform2752PlayerPathReal.lean),
[cached](../../src/Uniform2754TransportBottomDriverService.lean),
[MData.decode and MData.Hit](../../src/Uniform2752CoupledMiddle.lean).
[other_event_cases](../../src/Uniform2752CoupledRest.lean)
provides the middle-or-quarter implication on fams3. Count
only the middle predicate above, never all OtherEvent. Likewise
[actionTable2752](../../src/Uniform2752FinalPExtMeterRates.lean)
row 6 supplies the rate for D⋆ but also handles seeds. Counting
all row 6 slots would conflate those accounts.

For E the normalized triple sum, define K by §3 on the joint
draw. Sufficient intermediate inequalities for an arithmetic
lemma are

    E (ind ∘ launchI) ≤ 1 / 2^1500 + 119808 * floorQ * E K
    119808 * E K ≤ E starCount + 119808 * E middleCount
                    + 3115008 * 2^40 * ε
    E (ind ∘ linkedL) ≤ 6 * N * floorQ^2.

Use the pointwise indicator inequality for the §2 substitution,
multiply the second inequality by nonnegative floorQ, add and
distribute. For the unnormalized sum use total weight W times
each constant, including launchDelta ε. No independence between
the two indicators is used.
