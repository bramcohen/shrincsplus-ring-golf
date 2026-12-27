# Paying for a first inactive issue on the same reader

Paper proof for K = 5713. Lean references are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use the physical status and activity of
[Physical menu §1](Uniform2754WorkerThreePhysicalMenu.md#1-statement),
the destination of
[Deep read §2](Uniform2754WorkerThreeDeepRead.md#2-draw-the-addresses-after-the-labels)
and the conditional repetition estimate of
[Nonce risk](Uniform2754WorkerThreeNonceRisk.md).

## 1. Statement

A repeated retained label can spoil a sign at a
place with a successful owner return. The following
estimate charges the **first** such issue needed on
a kept path. It counts up to 26 different launches
per sign, including paid misses. The charge is made
on the reader even when its reply at that sign will
be wrong.

Let f, m and c be as in Deep read. Put

    C = 119808,     B = 26 C = 3115008,     γ = m/(1−24m).

Use the serviced experiment with the modification
of §2. Let U denote usability of the physical key k.
Set the following random variables to zero off U.

* D counts the reader steps at one designated
  ordinary address, including cache hits.
* M counts the **hits** of the middle input test
  of Physical menu §4.2, and Z counts its live
  opportunities. A hit is an observer event. It
  need not cause an actual disagreement.

Let I be the event defined in §3. It includes the
case of a first inactive issuing place on a kept
counted win with usable k and no earlier input
events. In particular there is no requirement
that the earlier sign history be empty. Write
`ε = Pr[¬U]`. Then

    Pr[I] ≤ f E[D] + C f E[M] + δ,
    δ = 2^−1500 + C f · 26 · 2^40 ε.                              (1)

The first term is a reader input fee. To see the
cost of the second, pay **all** the ordinary middle
events as well. By Physical menu (4),

    Pr[I] + E[M] ≤ f E[D] + (1+2^−60)γ E[Z] + δ.                 (2)

Indeed `C f ≤ 2^−60`. This increased middle fee
is available together with the existing output
test, by Physical menu §5.1. Thus (2) uses the
same posted estimate as the other first reads.
There is no second use of its fee for D or of
the increase for Z.

Under the mask laws giving `ε≤2^−160`, the fixed
extra cost after bias is less than `2^−225`.
Section 5 gives the precise insertion point. The
argument uses no conditional smallness of repetition
given a successful return or a usable mask. It also
makes no estimate on the chance that the submitted
**verification** place has not issued. That needs
a different argument.

### 1.1 Machine inputs to the charge

The call count uses **all** the columns of the
[signer layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/generators/sign_image_2752.py#L34-L39),
21 at HT0 and HT2 and 22 at HT1. The plain column
counts P in Upper inputs §1 omit nine columns per
layer. The proof also imports the separation of j⋆
from every reserved family in §2.2, including both
seed placements and the message frames. These are
paper inputs about the physical packets and chain
loops. The numerical check in §6 uses their values.

## 2. A charge before the sign

### 2.1 How many actions fit

Work with `3≤Q` and `q=Q−2`. Use the same
deterministic player tape, compiled raw tree and
public events as in
[Machine §4](Uniform2754WorkerThreeMachine.md#4-same-q-including-the-final-verifier).
Use the [capped player](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverUnderCap.lean#L16-L35).
On a counted win it gives the same success and
charge by [`under_exact`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverUnderExact.lean#L15-L38)
and the floors of
[Issue log §3](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table).
On a kept win use `All`, so each actual sign
on this run issues. Each such sign has at least
the following number of one-block calls.

| Disjoint part of the computation | Lower bound |
|---|---:|
| Startup through first parent of HT3 | 380724 |
| HT2 and HT0 full chains | `2·512·21·53` |
| HT1 full chains | `992·22·42` |
| Rows 45 through 2 of the final paid visit | 780143 |
| Total | 3217187 |

The first line is the sign prefix in Issue log §3.
For the next two, by
[Signer visit §§4–5](Uniform2754WorkerThreeSignerVisit.md#4-a-paid-interval-including-misses)
the issuing visit has one successful call to each
of these distinct layers. Use the leaf and column
counts of [Upper inputs §1](Uniform2754WorkerThreeUpperInputs.md#1-claims-at-the-call-boundaries)
and the one request per chain step in §3 there.
Neither endpoints nor coefficient requests are
needed in these two counts. For the last line use
the minimum over all three widths of the complete
fill in [Lower inputs §2.4](Uniform2754WorkerThreeLowerInputs.md#24-the-words-read-on-entry-to-owners)
and [Deep read §7](Uniform2754WorkerThreeDeepRead.md#7-checks).
This fill precedes entry to the final owner
search. The four counts refer to executed calls,
even on a repeated sign at the same message.

Let A,J,V count actual player hash requests, signs
and verification reads as in Issue log (5). By
[`Raw.eval`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L41-L68) and the key floor,

    A + V + 3217187 J + 380724 ≤ Q,        J ≤ 2^40.
    A + V + (B+1) J ≤ Q−380724 < q.                              (3)

The sign count has its own limit. The
[restriction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2754TransportBottomDriverLifetime.lean#L16-L22) starts at
`min q LIFETIME`, with [`LIFETIME = 2^40`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/ShrincsGolf/Parameters.lean#L35-L36).
It passes the same allowance through each coin or hash request,
spends one on each sign regardless of its reply, and at zero
returns without issuing another sign. Equivalently
[`safe_play`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2754TransportBottomDriverLimitedSafe.lean#L32-L38) gives
[`Raw.Safe`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2754TransportBottomDriverLimitedSafe.lean#L15-L18) at this allowance.
Induction along **any** branch of the restricted tree gives
`J ≤ min q (2^40)`. This also supplies the limit used in (6)
on extensions outside `All`.

The [security application](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d40d4c176c5c07b2b31e26efaf61ece393c92065/src/Uniform2752Leaf221Glue.lean#L47-L68) takes
`Q−2 ≤ 2^127`, hence `Q ≤ 2^127+2`. Larger budgets are covered
by probability at most one. Even within this numerical range,
the call floor alone would only imply
`J ≤ ⌊(Q−380724)/3217187⌋` on a kept win. It is the restriction
that supplies the uniform `2^40` in (3).

Here `3217187−(B+1)=102178`. In particular there
is room even for a terminal check at the common
horizon. The sign floor in (3) uses the fact
that the sign calls issue. The internal asks
leave the count of physical calls unchanged.

### 2.2 The internal tree

Use the one-block query j⋆ whose integer is 255.
It is unframed, outside the lower and upper packet
sets and both seed placements. All these forms
have low byte among 0, 1, 2, 3, 4 and 231. Reserve
its independent background word unchanged for the
whole experiment. In the internal tree of
[Lookup §3](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action),
recursively replace each sign constructor by B asks
at j⋆ **before** the same sign constructor. Ignore
their answers in the continuation. Keep the same
encoding and decoding of sign replies. Equivalently
form `R(0,t)=t` and
`R(i+1,t)=ask j⋆ (fun _ => R(i,t))`, and use
`R(B,t)` at the translated sign t.

Give **every** ask at j⋆ the input fee f and no
output test. It is harmless for an original player
ask to use the same address. It always gets that
same background word, whether or not a cache entry
was present. On other addresses the inserted asks
change no cache test by
[`cached`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L23-L30).
They are silent steps in the digest core. By
[`hashBranch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L37-L55)
and [`path_other`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLivePath.lean#L46-L54)
an ask there still adds a read to the history
and consumes one step even with a cache hit.
The projection in the posted estimate counts it.

Use the actual length of this enlarged internal
history for every tape index. There is **no**
attempt to couple the remaining tape to the indices
of a shorter service. Earlier sign tickets, first
reads away from j⋆ and grants use the same rules as
before. In particular a first public read on the
free set in Deep read §3.3 is still determined by
the strict prefix of this tape. Use its permutation
on the enlarged history.

* The `Safe` proof of Lookup still holds. Each
  added ask has the same safe continuation at
  every word, by induction on the number inserted.
  There is no extra sign.
* The channel does not need to detect insertion.
  At j⋆ its uncached other field is constant in
  the tape and the fibre table. At all other
  requests and at signs use Deep read §§3–5
  with the new length, including on unreachable
  histories. This preserves `Timed` and `Public`.
* For every permitted sign allowance the capped
  raw tree is safe. Thus an observed sign with
  enough remaining steps has allowance. The
  q-step observation rule and the reconstruction
  of [Reader fees §2](Uniform2754WorkerThreeReaderFees.md#2-objects-in-the-estimate)
  apply with the extra ordinary fee f, also on
  paths terminating in the middle of the added
  asks. No raw action is generated at missing
  indices after termination.

One may therefore compare physical and reader
prefixes by matching original actions and inserting
B silent steps before each sign. Equation (3)
gives the budget for such a comparison on all
kept wins, including very late verifier reads.

## 3. First project, then count

### 3.1 Which witnesses are needed

Use the joint draw of the service and its destination.
On U consider kept counted wins at the destination.
Use the actual run of the capped player, which still
wins by §2.1. All its signs issue. The final owner
search of each such sign returned one. Thus by
[Changing the base §4](Uniform2754WorkerThreeRebase.md#4-the-physical-search-in-normalized-coordinates)
an inactive **issuing** place has a repeated label
among the examined entries. A failed search on an
earlier paid visit gives no such inference.

Take the first sign with inactive issuing place, if
there is one. Let Iₚ mean that this sign ends at p,
and that on the serviced history up to its sign
command there has been no input event of Deep read
or Physical menu. Require common public history
through the preceding original commands and the
presence of the command after its B added asks.
When the higher service is refined, also exclude
its input events there, under §3.2 below. Let I
be the union over p. No avoidance of output tests
is necessary for this definition.

To see sufficiency, start a kept win with usable k.
The public key and argument token agree by
[Changing the base §3](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key).
On every public read use the first-read agreement
of [Deep read §3](Uniform2754WorkerThreeDeepRead.md#3-a-service-that-can-run-before-the-tests)
and the cache. Prior to the designated sign, every
issue is at an active place, so use
[Deep read §5.2](Uniform2754WorkerThreeDeepRead.md#52-agreement-including-before-a-later-failed-sign).
By induction the common history continues, with
the same framed reads and delivered bytes, until
an input event or this sign. In the latter case
(3) allows all B added asks. Thus the absence of
the earlier input events implies the stated
synchronization. In the absence of any inactive
issue the same comparison continues through the
verifier until an input event or the end.

### 3.2 Data that may be used for a projection

Work on the **destination** law before filtering by
U or `All`. This is the installed law by Deep read
§§2–3. Include sk, the player tape, the installed
coefficients and any background overwritten by
the delayed placements. For the present higher
service the necessary data besides the table are
just these original independent sources. Do not
adjoin as extra fixed coordinates the service tape,
the processed options, the status vector or the
prepared functions at their realized indices.

At each p use Vₚ of Nonce risk §1, namely the five
genuine full nonce replies per quarter site, at
the actual row-two operands. Their addresses are
determined by the deep table. In particular at
fixed deep table we have ordinary independent
coordinates, even for nonces never used. The
additional data just listed leave the conditional
distribution in Nonce risk (1) unchanged. The
map event G there is determined before Vₚ.

For clarity, these are the precise requirements
on a more restrictive higher service in this proof.

1. Its destination still has the preceding installed
   marginal. Any further data used **as fixed data
   in a projection** preserve Nonce risk (1) with
   the same G. For example one can generate higher
   records solely from higher answers and independent
   auxiliary coins. Any conditioned mask law used
   for the reader must average back to this marginal.
2. On two supported realizations with these
   destination coordinates equal apart from Vₚ,
   the higher key, argument token, failure sets
   above the owner layer and the inputs t for
   owner searches agree. Before any issue at p,
   at the same prefix of actual asks and earlier
   issued tickets, the higher input events for
   **agreement** are the same. Decisions based
   on higher data and released upper cuts of
   those earlier tickets suffice. No condition
   is needed on higher output tests.
3. On the common kept prefix and on the issuing
   prefixes used in §4, higher public answers
   agree with the destination through absence of
   the higher input events. Upper marks needed
   at an earlier active sign are available with
   its ticket. These statements must apply even
   if a later sign fails. Keep the timing and
   independence properties of Deep read.

With the full higher data in Deep read these
properties follow directly. Compute all higher
choices of Changing the base §3 over all allowed
extensions, as amended in Physical menu §2.
They use no Vₚ. Ordinary higher replies use the
common background and the seed test is already
in Deep read. Other than seed requests the higher
service now has no input event. These checks do
not yet prove an upper **price for descent**.

### 3.3 An event determined without Vₚ

At a fixed p retain only the destination data of
§3.2 with Vₚ deleted. Call the resulting projection
πₚ. For a destination z define

    Lₚ(z) ↔ some supported joint outcome in Iₚ
             has projected destination πₚ(z).                     (4)

Everything is finite. Thus (4) depends only on
the indicated projection. For instance the
quantifier varies the missing replies, and also
ranges over all possible service tapes and fibre
tables in a witness. It need not preserve the
usability, status at p or selected labels at p
of the current sample. Using the **actual**
usability or `All` as a conjunct of Lₚ would
invalidate this argument.

On Iₚ there is an examined repetition at p, hence
`repeat p` of Nonce risk §1 on the destination.
The full tip lists include every actual examination,
by Physical menu §3. Also Lₚ holds there by taking
this sample as witness. Consequently Nonce risk (2)
gives

    Pr[I] ≤ 2^−1500 + C f E[∑ p, 1[Lₚ]].                          (5)

This step needs no way of recognizing a dirty
issuance from a prefix. To bound the mean on the
right we need the following property of all
extensions of (4).

### 3.4 The same physical marker

Fix a witness in (4). In its actual run the
designated issuing visit is the **first** owner
launch at p. Indeed all earlier signs issue and
the current one issues too. An earlier launch
in any of these signs would have completed with
the same physical status one, by Changing the
base §4. Such a return in an issuing run exits
on this paid visit, so is impossible earlier in
the same sign. In a prior sign it would be an
earlier inactive issue, since the actual block
has the same activity. These alternatives exhaust
the possible earlier launches by
[Signer visit §§5–6](Uniform2754WorkerThreeSignerVisit.md#5-closing-the-induction-and-identifying-the-issue).

Take the marker of [Nonce risk §5](Uniform2754WorkerThreeNonceRisk.md#5-using-a-first-launch)
at hexadecimal PC `7164`, with position at 4320. In this sign it
is among the first 26 owner launches. No earlier
internal call in the actual run used Vₚ, by the
packet separation there. This includes the deep
fill for the very visit about to launch.

There was **no earlier public request** in Vₚ
either. At the first such read in the witness the
earlier issued tickets would include none at p.
The common history and the processed-ticket
identity of [Lookup §7](Uniform2754WorkerThreeLookup.md#7-the-actual-choice-of-release-sets)
would give empty 𝒞 there. At a genuine packet
the missing left row-two operand would match,
an input event in Deep read §4.1. This applies
even with a nonce never examined and even on
this inactive block. It contradicts Iₚ.

Now replace the missing Vₚ words arbitrarily.
The actual computation, including its keys,
player continuations, sign calls and replies
up to that marker, is identical. This follows
by instruction induction since no request up to
that point uses a changed address. The marker
and its ordinal are the same. Earlier issuing
signs have the same actual scan data and field
values. Their places differ from p and remain
active because only Vₚ changed. The conclusion
about the current sign stops **at the marker**.
In another extension it need not issue.

In particular, for a single z all the p in
(4) have such markers in **one** actual capped
computation. This uses the same fixed player
tape and actual table z for every p, even if
their witnesses were different. The computation
is taken also when `All` fails, ignoring the
deletion test. It has at most `2^40` signs by
the cap. Each sign has at most 26 counted
positions, since every counted marker is among
its first 26 and one marker specifies one p.
We have proved the unconditional bound

    ∑ p, 1[Lₚ(z)] ≤ 26 · 2^40.                                    (6)

## 4. Transfer to the serviced path

### 4.1 Changing the sampler with the same physical prefix

Fix a **usable** joint sample at destination z
and a p with Lₚ(z). Compare the sample's reader
to its own physical run through the command
starting the sign of §3.4. Use the witness of
(4) only for facts about the common physical
prefix and absence of certain earlier input
events. In particular we need no identification
of the witness's service tape with the new one.

By §3.4 the physical commands through the start
of that sign are identical to the ones in the
witness, with identical prior responses. They
have room for the enlarged history including
the B added asks by (3) **on the witness**.
The public key and argument token in the new
sample agree with the physical ones since the
higher data are unchanged from this witness.
The new mask can differ. The following induction
either synchronizes all these earlier commands
of the new sample or obtains a middle hit at p
in its service.

* At an added ask use §2.2. At an earlier sign
  command its message really issues on z, at
  the same active place as in the witness.
  Apply Deep read §5.2 on this prefix with the
  **new** usable mask. The actual success and
  the returns on all its preceding paid visits
  give compatibility. The chosen salt and digest
  are unchanged. The new reader can use its own
  walk and cache, even when it first touched
  this message at a framed ask. It gives the
  actual bytes by that same lemma.
* Every framed read gives the full actual word
  by the support identity of Deep read §2.1.
  In particular, if a message has no previous
  or future issue here, equality of options in
  the two draws is **unnecessary**. The fibre
  tables may differ. The delivered answer is the
  same word of z. The channel uses exposed issue
  tickets and public replies, and has no access to
  the core's other unreturned lookup information.
* At a first unframed read the prior public asks
  and all earlier processed issue tickets agree
  with the witness. Thus the same first-read
  decisions and 𝒞 hold. The seed and deep tests,
  including the missing quarter child test even
  at p, depend only on this history, sk and the
  deep array. All are unchanged and absent.
  At a different place the middle test uses the
  physical records, active bit, x and exclusion
  sets there. They are the same. In fact one
  recovers all these tested quantities by running
  the isolated search with its genuine bank on
  the destination block, using Physical menu
  §§2–3. The free-word change preserves them.
  At a higher read use §3.2, since there has been
  no issue at p. All the indicated input events
  are therefore absent, except possibly the
  middle test at p.
* At p, if the latter test hits, stop the induction
  at **that observed step** in this reader. The
  address identifies p. Otherwise the first
  response again agrees by Deep read §3.3 and
  Physical menu §4.3. On a repeated read use
  agreement at its own first read.

In each continuing case the original continuation,
sampled player actions and replies thus agree.
The new public reader reaches the next command,
using the same number of allowances and enlarged
positions. No step requires that physical responses
came from the same **kind** of cell in the two
samples. In particular a public address at p can
change between a prescribed and a free middle
cell. Each sample has its own full-word agreement
unless the indicated input event occurs.

### 4.2 Distinct charges

Partition the p counted at z by this induction.
In the first group the new service reached the
B added asks for the indicated sign and completed
all B. At most 26 counted p use this sign by
§3.4. Distinct signs on this common prefix have
disjoint such intervals of the service. Original
asks at j⋆ can only increase D. Thus this group
contributes at most `26 D/B`.

For each remaining p use the hit given by §4.1.
These hits are distinct, since a middle packet
has just one position. There are at most M of
them. The hit need not be the first hit in a
run that continued, nor need it have changed the
answer. This gives on every usable sample

    C f ∑ p, 1[Lₚ(z)] ≤ f D + C f M.                              (7)

This argument bounds a sum with all indicators
evaluated at **one** z. Applying a lifetime bound
to each witness separately would give no such
estimate. Taking means in (7), using (6) on
unusable samples and substituting in (5) gives
(1). All indicators in the right side of (7)
are events of the priced service on the given
joint sample. Their means therefore use its
unrestricted law, as required in (2).

## 5. Insertion in the total loss

Use the postulated mask
[`Laws` and `usableMass`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyMass.lean#L73-L84)
for these very keys. With
[`biasFactor`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Rates.lean#L8-L13)
denoted by β,

    β = 1+2^−80,        ε ≤ 2^−160,
    26 C · 2^40 f ε < 2^−226,       β δ < 2^−225.                 (8)

Indeed `26 C = 3115008 < 2^22` and
`40−128−160+22 = −226`. The second strict
inequality follows with the stated β and the
additional `2^−1500`.

Here is a precise bookkeeping consequence.
Let Pₖ on usable keys be the mean of the sum
of fees plus the single indicator of output
hit or signal in Reader fees, with the rules
of Deep read and §2.2 and the increased γ of
(2). Additional admissible tests can share this
reward, subject to the same reader estimate.
Choose `Pₖ=1` on unusable keys. Let a be the
installed probability of a kept counted win.
In particular a already includes the test `All`
**inside** the installed experiment.

Call R the remaining part on usable keys, after
excluding every paid input event, the output or
signal union, and I. Then

    a ≤ E_keys Pₖ + δ + Pr[R].                                    (9)

Indeed apply the input estimates to the whole
usable service law. Use (2) for the union with
I, bounding the probability of a middle hit by
its count. This accounts for both the address
fee and the raised part of γ. Use the other
fees once each and the single output or signal
indicator once. On unusable keys use the unit
bound. This proves (9) without any conditional
estimates on the remaining wins.

Every sample of R has only active issues and a
common history through verification by §3.1.
For example if the higher argument bounds R
by `q·perAction`, (9) and
[Issue log (2)](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure)
give the bridge

    actual ≤ 2f + β (E_keys Pₖ + q·perAction).

The outer completeness deletion used f there.
The new fixed cost `β δ` fits inside a second f
by (8). This leaves `2f` of the `4f` limit in
[`mixed_horizon_fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalFixedLoss.lean#L27-L41),
without using any of the per-action allowance
for (1). For the other inputs use the comparison
on the reader mean, with zero gap, as in
[Local reads §7.1](Uniform2754WorkerThreeLocalRead.md#71-using-a-mean-saving-across-keys).
The comparison on unusable keys has no driver
price requirement and the unit price applies
there. The argument is conditional on the mask
laws, the other prices, the completeness and
machine hypotheses and the bound on R. It does
not supply them.

## 6. Reproduction

Run `python3 -IB scripts/Uniform2754WorkerThreeLaunchPrice.py`
from this directory. The [check](scripts/Uniform2754WorkerThreeLaunchPrice.py)
uses exact rational arithmetic for (2), (3) and
(8), including the output margin when charging
the increased fee.

It also illustrates why the two cases in §4
are needed. Take three places with five equally
likely values each. At a place two values give
dirty issuance, two active issuance and one a
miss. Before the first sign, test a chosen subset
in order, hitting at one of the active values.
Try up to two launches per sign in the given
order until a return, and stop on exhausting
the places, a failed sign or a dirty return. In
the example the service can stop on the very
first hit. A residue test on **all three values**
determines usability.

For every order, test subset and one of five
residues, mark as witnesses the usable outcomes
with no hit reaching a dirty return. Project away
just that place's value. The program checks
containment in the actual markers for every
extension and, on usable extensions with a hit,
containment in the singleton of the first hit.
It checks the projection bound separately for
each choice of order, subset and residue, with
dirty probability `2/5`. There are 30,000 outcomes,
14,112 witnesses and 44,100 projected outcome
and place pairs. Of the latter 31,752 reach
the sign in the service, 3,528 use a hit and
8,820 are on unusable outcomes.

This example checks a finite counting rule. The
arguments for the machine prefix, actual table
law and reader comparison are on paper.
