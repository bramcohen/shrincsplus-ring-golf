# The reader path estimate on the joint draw at 2,752 bytes

## 1. Statement

Use the physical draw of [ReaderMixture](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d72e8c3d53ab96cb58d46087eb32a3febac217f6/docs/reduction/ReaderMixture2752.md),
including its **fourth family** in the suffix schedule and input
test. Take the player and Q of [ReaderAssembly](ReaderAssembly2752.md).
Write

    f = 2^−128,    N = Q−6,    C = 119808,    B = 26 C,
    ε = Pr[unusable],          δ = 2^−1500 + B·2^40 f ε.

Let X be the indicator of honest success for every message and
a counted win in the installed trial. Write T for the suffix fee
and η for one indicator of a mark or the core signal. Give these
two variables value zero off usability. Then on paper

    E_inst X ≤ ε + E(T+η) + δ + 6 N f².                         (1)

The right side uses the original joint weights. I use the image,
record, menu and conditional repeat results cited below. This
supplies the path and price step of ReaderAssembly §4 under those
paper results. It does not certify their Lean implementations.

## 2. One path cover

Write X′ for X on the destination. By the joint marginal E X′ =
E_inst X. Use its actual player coins. In all counts below use
first public reads of the **service** including verifier reads.
Use all N suffix positions, leaving time for repeats, signs,
insertions and halted steps. Set all counts and events to zero
off usability. Define

* S as a match on either seed candidate list,
* D₀ as the number of nonseed deep and quarter hits,
* M as the number of middle hits,
* A as the number of upper hits,
* I as the guarded earliest inactive issuing event of
  [PlayerResidual §§2–3](PlayerResidual2752.md),
* L as its two linked exceptions in §5.

On usable draws we claim

    X′ ≤ 1[S] + D₀ + M + A + 1[I] + η + 1[L].                    (2)

Fix X′=1. Work through the implications only if none of the
preceding payments applies. In particular do not impose prefix
agreement on every possible serviced sample.

### Enough positions and agreement at signs

Let a,v,r count original public asks, verifier reads and signs.
The key and successful signing phases counted in
[LaunchPrice §2](Uniform2754WorkerThreeLaunchPrice.md) give
380724 + a + v + 3217187 r ≤ Q. This is a call count, including
repeated calls. Hence

    a + v + (B+1) r ≤ Q − 380724 − 102178 r < N.

The four extra positions are outside N. Use exactly B inserted
asks at integer 255 before each sign. They do not alter the
original continuation. The enlarged suffix therefore reaches
the actual verification. The other counter allows up to 2^40
signs. Use [ReaderService §3](ReaderService2752.md) to identify
the observations at suffix i with those at 4+i, including when
the prefix has already cached the reply at 255.

All gives an actual signature for each message on this very
destination by [PlayerGuards §2](PlayerGuards2752.md). For each
agreed prefix, a genuine uncached ask gives S by
[gen_list](../../src/Uniform2752PlayerPathReal.lean), using the
snapshot before the answer. A nongenuine differing ask gives a
deep, quarter, middle or upper hit by ReaderMixture §4. Its last
family includes hidden live operand equality even with a wrong
folded operand. Repeats agree by the first answer.

At a sign, keep the first inactive **issuing** visit if any.
All earlier public commands agree by induction and its B inserted
asks fit by the preceding inequality. With no earlier input hits
this is a witness of I, even if both replies agree. Otherwise
the issuing visit is active. The compatible rows and
[IssueLog §§4–5](Uniform2754WorkerThreeIssueLog.md) identify
the opening. Each earlier paid miss or bitmap skip excludes
its opening, and the first successful visit gives a present
one. Repeated messages use that same opening. The current
ticket is included in the merged grant. Thus every required
cut is available, including a cut with empty verification suffix.
The reached upper records give the other siblings, accepted
digits and nonces. By [PlayerInputs §4](PlayerInputs2752.md)
the serviced writer gives the same signature bytes. This argument
uses the inputs and return of the completed command through its
issue, so needs no success assertion about a service following
a discrepancy.

Induction gives agreement through the final state, and every
actual sign was active. In the terminology of [SignSplitKG](../../src/Uniform2752PlayerGuards.lean)
one may use FirstInactiveIssue = I, HigherUnavailable = False,
InactiveVerify = False and UpperFail = I ∨ L. This treats the
verifier place by descent below, without assuming it was active.

### Verification and the core

Assume additionally η=0 and L absent. For each submitted read use
its first public occurrence. On a free cell it returned the tape
word now at that address. A protected output match would mark
at that occurrence, subject to the linked-order check in §4.
On a prescribed cell either the reply was supplied in full or
a missed input was counted. In particular a previous cache hit
does not let a newly opened operand justify an earlier skip.

The key chain identifies the ordered top pair by
[ReaderLinks §§3–5](Uniform2754WorkerThreeReaderLinks.md).
At each submitted nonroot join an examined match identifies
the selected entry and its two ordered children by
[Selection §6](Uniform2754WorkerThreeSelection.md). A free
match would mark. For a double tip use the same linked argument
to identify the examined triple and nonce.

At a reached leaf an opening has yet to be proved. Use the
last coverage slot of [IssuedLeaves §5](Uniform2754WorkerThreeIssuedLeaves.md).
It forces a final step in one of the last three columns. A free
match would mark, and an unavailable live input at the prescribed
packet would hit A. Thus there was an earlier processed opening.
Use its screened word to go back to the cuts. No column can pass
below its cut without an unavailable live operand. The last slot
recovers the pair of preceding folded endpoints, the preceding
two slots the next four, then the plain endpoints follow. Equality
of digit sums forces equality at every cut. With the opposite
sibling supplying the carry, an examined accepting judge call
identifies the successful pair since acceptance stops the search.
A free acceptance would mark. Repeat through HT0. Its opening
was an active issue at this place. This gives the four clear
addresses and the opposite top operand needed for the token.

Apply [PlayerDescent](PlayerDescent2752.md) with the final helper
closure. Starting at the ordered owner pair recover the selected
owner, half and quarter records. For each unary step a protected
match identifies its genuine input and closure membership.
At a join both children are required. If a prescribed reply had
been skipped because an input was unavailable, the first missing
side, hidden unary or first eligible middle side would have hit. These tests
use the closure at first read, contained in the final one.
Maintain genuine child zeros in order through rows 2,…,45.
At the last leaf the step with output degree 33 takes the
degree-34 guard operand, and output degree 34 takes the low
128-bit seed value. Compare the full submitted operand even at
the last cut. No step from that value to a secret is required.

Descending row induction gives the ordinary mate conditions,
with the row-zero digit-zero exception of Event.covered.
A sufficiently high helper send suffices directly. Otherwise the
two child zeros give the joined recursion. At row 45 use the
separate sibling, leaf and parent tests of
[OpeningGrant §4](Uniform2754WorkerThreeOpeningGrant.md).
This gives the digest event on the final helpers. The full-site
closure of PlayerGuards §1 agrees here since every child required
at a physical conclusion is physical.

Finally use [MachineReader §5.1](Uniform2754WorkerThreeMachineReader.md).
Inserted reads are unframed. Every original framed ask updates
the core even on cache reuse. Each sign updates it on the same
opening. Hence the final list is exactly the first issues of
distinct messages in reverse order, retaining equal digests from
different messages. The submitted digest is the full framed
destination reply. If already signed at this salt, the recovered
marks, nonces and ordered operands give byte equality by
[Bytes](Uniform2754WorkerThreeBytes.md), contradicting a counted
win. Otherwise IssueLog §6.1 gives a signal at the original core.
This contradicts η=0 and proves (2). No separate digest event
is billed after this implication.

## 3. Live fees on the unfiltered draw

Put m = ⌈2^64/131⌉ / 2^185, γ=m/(1−24m) and
γ′=(1+2^−60)γ. Use [actionTable2752](../../src/Uniform2752FinalPExtMeterRates.lean)
and ReaderService §4. Let J count uncached seed opportunities,
H₀ the live nonseed deep and quarter fees, Z the number of live
middle tests, H the upper input fees, and D⋆ **all** suffix asks
at 255 including repeats and unfinished sign padding. Take each
to vanish off usability. We need

    E 1[S] ≤ f E J,   E D₀ ≤ E H₀,   E M ≤ γ E Z,   E A ≤ E H,
    f J + H₀ + γ′ Z + H + f D⋆ ≤ T.                              (3)

For each estimate first sum out the conditional source key. The
physical free words can be marginalized because the service does
not consult them. Test results are observers only. In particular
a prior hit is never used to decide a subsequent response.

**Seeds.** Use the exterior of [PlayerPath §4](Uniform2754WorkerThreePlayerPath.md).
Hold the indexed data, physical player coins, normalized records,
label preparations, independent background, starts, options and
service tape fixed, leaving both secret halves free. Chain values
are obtained by index. Placement at the true seed affects the
destination, but the public rule at every coefficient and salt
candidate uses the background, and the deep seed uses the tape.
Seed addresses do not enter the exposed row decisions. Thus
usability, processed service and candidate lists agree on this
whole fibre. This includes the fourth family, since its chain
packet depends on indexed starts and earlier labels. Among
2^256 pairs at most 2^128 match a given candidate. Use a union
bound on the lists, counting bottom, coefficient and salt forms
once each. No secret halves are fixed by the honest test here.

**Deep and quarter.** For each possible tested location vary
its independent projection while holding its entire lookup
function fixed. Use normalized owner data, leaving physical
placements to follow the variation. On a run selecting this
location it was unavailable throughout the strict prefix by
monotonicity. The response rule then uses no value from it.
Induction fixes the history, missing side and supplied operand
on the entire fibre. [DeepRead §4.1](Uniform2754WorkerThreeDeepRead.md)
therefore gives m for an ordinary label, at most rateV for the
guard and f for the low 128 bits. The respective live fees are
row 2, row 8 at output (45,33), and row 7 at (45,34).
The seed itself is in J. Extra sites of PlayerGuards §1 have
ordinary labels and do not change any physical closure.

**Middle.** On the active record vary one selected variable,
keeping its prepared lift function and other independent data
fixed. By [PhysicalMenu §§3–4](Uniform2754WorkerThreePhysicalMenu.md)
its law excludes at most 24 other examined labels at its site
and degree. A hidden variable was hidden at every preceding
response. The first eligible side uses membership outside the
fixed exclusion set, independent of the value varied. Thus the
live test and candidate remain fixed, and the conditional mass
is at most γ. For a matched skipped pair an eligible fixed
source is impossible by FixedIn. Hence testing the first
eligible side suffices even with both sides hidden. Sum over
the possible selected variables and indices.

**Upper.** For an interior step vary its preceding full word
as in [UpperLaw §6.2](Uniform2754WorkerThreeUpperLaw.md). The
unavailable label is never an exposed final endpoint. The
unconditional skip in family four leaves every earlier answer
unchanged, including when the physical prescribed address moves.
No comparison with the submitted folded operand is used to select
the test. Its mass is at most m ≤ rateC. At a start use the
coefficient image, marginalizing raw representatives inside its
fibres. Within a group of g leaves freeze only the ordered list
of earlier distinct opened points and their evaluations in that
group, with other independent data fixed. The exposed records
use final chain words sampled independently of that polynomial.
Replacing the polynomial by any one agreeing on that list
preserves the prefix by induction. A previous opening receives
the same values, unavailable inputs are skipped and repeats use
the same cache. Thus any nonempty class is the full evaluation
fibre. There are at most 2g revealed starts by the screen and
the common word at each leaf. The new point is distinct. The
2g+1 evaluation law of IssuedLeaves §§2.3,3.3 gives the field
reciprocal, rateP0. These are rows 9 and 10.

The four estimates can use different partitions. At each suffix
index the packet classes just priced are disjoint. Row 1 pays
γ′ when the middle test is live. Seed forms and every suffix
ask at 255 have row 6. Only the latter include repeats. Mark
allowances on these and the other rows use the output component
of the very same action. This proves the pointwise budget of
(3), with no use of the four initial fees.

## 4. Two residual costs

**Linked outputs.** Fix the preparation before the suffix tape.
At each first free read the current word is uniform given its
strict past. Each free nonterminal matching a specified full
intermediate costs f², at most N f² in total. Outside this
exception each successor along such a link is free by recovery
of the full intermediate from the next packet. In increasing
first-read order each saving predecessor determines exactly one
successor, so distinct spending terminals cannot share it.
Applying this to every prefix gives the required balance before
an ordered terminal. Thus row 11 saves a slot and rows 12 and
13 can test the two- and three-stage terminals respectively.
This justifies use of the mark in §2.

For unordered occurrences use PlayerResidual §5. A link to a
specified earlier query costs f². For a fixed successor queried
in a later interval, sum the predictable indicators of its first
read. Their sum is at most one. Hence a terminal match costs
at most h₂=4m or h₃=5f+6f² over the entire interval. With stage
times a,b,c, charge b<a for the double and c<b, b<a<c or
b<c<a for the triple. In the latter two cases fix b,a and
charge the terminal at the successor of b after a or between
b and a respectively. This gives

    E 1[L] ≤ N f² + C(N,2) f² (h₂+3h₃) ≤ 6 N f²,

where C(N,2) denotes the binomial coefficient. Indeed h₂+3h₃
is below 20f and Nf ≤ 1/2.

**Inactive issue.** Work on the installed destination with
player coins. For each p omit V_p consisting of the five full
nonce replies at each genuine quarter site there. Let P_p mean
existence of a supported witness of I at p with that projected
destination. Write K₀ for the sum of these indicators. The
projection forgets the service tape and status at p. In
particular it imposes no usability or honest test on an
extension. The conditional bound of [NonceRisk §1](Uniform2754WorkerThreeNonceRisk.md)
applies outside one common exceptional set of mass at most
2^−1500. Since the actual successful inactive issue implies a
repeat on the full lists, integration gives

    E 1[I] ≤ 2^−1500 + C f E K₀.

Here is why the projection bound of PlayerResidual §§3–4 applies
to this exchange. Before the witnessed marker no earlier
successful launch at p is possible. It would have terminated that
scan or supplied an earlier inactive issue. Private operations
before the marker avoid V_p. A previous public read of such a
packet would have hit the missing-child test since no ticket
there has opened. Every extension therefore has the same actual
prefix through the marker. All markers occur in the single capped
execution of the extension, so K₀ ≤ 26·2^40 even off usability.

On a usable extension compare its service up to that sign.
From the common upper destination, secret and coefficients
recover the chain replies in class order, then the upper atoms
and key calls. The exchange only changed free words. For the
fourth family the live operand and its availability therefore
agree at the common prefix, since all prior opened tickets were
elsewhere and no future opening at p is used. Framed replies
agree by decoding, earlier active payloads use their own current
grants and the deep bank and other places' records agree.
Only a middle hit at p can interrupt the comparison before
the B inserted reads. Indeed even if a cell at p has switched
between prescribed and free, absence of the new hit gives
agreement with the new destination by its own exchange. The
destination reply before the marker has not changed. Different such places require different
hit slots. Otherwise the B reads are in D⋆ and one sign covers
at most 26 places. Thus K₀ ≤ 26 D⋆/B + M on usability and

    E 1[I] ≤ f E D⋆ + C f E M + δ.

## 5. Sum

Pay the unusable branch by ε. Take the expectation in (2).
Combining the middle and inactive charges uses

    (1+C f) E M ≤ (1+C f) γ E Z ≤ γ′ E Z

since C f ≤ 2^−60. The other input charges and f E D⋆ fit by
(3). This leaves exactly (1). The expectation of η enters
once. Applying [ReaderTop §5](ReaderTop2752.md) to the same
amount now gives the top comparison with Completeness and the
installed change of law. No further price for a raw digest
event is needed.
