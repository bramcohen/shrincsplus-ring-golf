# Paying for a secret-address read on the player path

The player part of [R6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/docs/SKELETON.md#L1937-L1948) can use **one input fee on the same public action**.
Under the hypotheses below this event uses none of the separate loss cap.
An estimate of its probability alone would not give that conclusion.

This is a paper argument for the 2,752-byte route. It uses the
successful-call descriptions and the sampling in
[Deep read §§2–4](Uniform2754WorkerThreeDeepRead.md#2-draw-the-addresses-after-the-labels).
Section 3 also gives a direct bound on the real event on kept wins,
without assuming that the priced simulation can finish a sign.
Section 4 gives the payment, which only needs agreement up to the
current command. Section 5 identifies the reader interfaces on
`20a8512f`. The [finite check](scripts/Uniform2754WorkerThreePlayerPath.py)
tests the counting and the split at the first discrepancy.

## 1. Three kinds of public read

Write α and σ for the low and high 128 bits of the uniform key.
Put

    f = 2^−128,      c = (256/131 + 2^−51) f,      q = Q−2.

Work on the branch that uses the reader estimate, with Q ≥ 3.
Only **public** requests count. A private request by key generation
or signing does not consume any of the following fees. A read in
the final verifier, if included, uses its existing position in
the same list.

Use these disjoint forms of one-block request. A letter in the
last column stands for a single coordinate of the key.

| Form | Public fields | Coordinate and candidate |
|---|---|---|
| Salt | Words `2,u,v,m₀,m₁,m₂,m₃,0` | α, `u+2^64 v` |
| Coefficient | Words `a,w,u,v,0,0,0,0`, low byte of a equal to 1 | σ, `u+2^64 v` |
| Bottom seed | A deep packet at row 45, degree 35 with operands x,y | σ, x |

In the last row use the ranges of Deep read §2.1. The equality
test zero-extends σ to 129 bits. A candidate at least `2^128`
never matches. Allow y to be arbitrary. Genuine placement requires
y=0, so dropping that test is safe for an upper bound.

For the first line use [the two input blocks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/HonestSaltWire.lean#L16-L31)
and [Status §2.1](Uniform2754WorkerThreeStatus.md#21-four-disjoint-sets). In particular a
different message does not give a different key coordinate.
For comparison the older [secretAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Alias29ColumnSaltAddress.lean#L14-L25)
also recovers these [two limbs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Alias29ColumnSaltLow.lean#L54-L61).
For the second use [request and distinctness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754ImagesAddress.lean#L6-L50)
and the [coefficient block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Alias29TreePackets.lean#L24-L32), extended to all a,w in Deep read.
For the third use
[the packing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottom.lean#L16-L20) and
[terminal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottom.lean#L59-L62). Its low byte is 231.
All three forms are unframed by [frame_eq](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Alias29ColumnMessage.lean#L39-L57)
since a message query has low byte 3.

**Stop the third row at degree 35.** At degree 34 the input is
the low 128 bits of a reply and the output has a guard test.
That is a different row, with its own fee and output bound.
The degree-35 input fee above pays for the shared σ only.
No output test is made on any of the three rows in the table.

## 2. A two-coordinate count

Consider any list of q or fewer public actions determined by
data independent of α and σ. Include actions with no test.
Let L be the set of distinct candidates for α on this list
and H the **union** of the valid σ candidates on the last two
rows. Use just the first public read at each address. Let J
count these first reads of the three forms, including repeats
of a candidate at different addresses. Write I for at least
one coordinate match.

At fixed list the fraction of pairs avoiding I is

    (2^128−|L|)(2^128−|H|) / 2^256.

Thus

    Pr[I | list] = f (|L|+|H|) − f² |L| |H| ≤ f J.                 (1)

This also bounds the event that the list meets a genuine
placement. A repeated public read of a genuine address has
the same candidate as the first one. No factor for the number
of messages, coefficient indices, bottom positions or previous
issues occurs. The two high-coordinate families cannot be
treated as independent samples of σ.

There is no restriction to keys avoiding any earlier match.
Even on a list of two distinct low candidates, excluding one
before averaging the second changes its conditional probability
to `1/(2^128−1)`. The count (1) takes the union on the whole
list. Equivalently, on the whole product, the mean number of
matches is f times the number of valid tests, by linearity.

## 3. A direct estimate on the real path

Here `All` means honest success for every message at the given
key and table, as in [Issue log §1](Uniform2754WorkerThreeIssueLog.md#1-one-deletion-before-change-of-measure).
Let E be the event that on a win within Q the player asks at
least one genuine address in §1. Then

    Pr[All ∧ E] ≤ f E[J₀] ≤ q f.                                 (2)

The count J₀ is on the auxiliary list below. This works under
the installed law, and also under the original uniform law.
For the latter use uniform raw coefficient words in place of
the installed sequence of a layout and then raw words in its
fibre. No assertion about a **conditional** win probability
given `All` is needed.

### 3.1 Coupling all pairs

Use the finite table on the common domain containing all
one-block requests, extended by the same default elsewhere.
Fix independent sources as follows, leaving
both key halves undrawn. No public-tape permutation is used in
this section.

1. Prepare the coefficient array by index, and the salt reply
   at every message independently of its eventual address.
   Use one independent uniform background word at **each**
   address of these forms for the case where it is not used.
2. At each bottom seed site prepare an independent 256-bit
   reply and an independent uniform background at every
   possible operand pair. All remaining calls use the same
   table at the same physical addresses in every extension.
   Take independent uniform entries there.
3. At a particular α,σ place the prepared words at the two
   genuine forms in the first step and at `(σ,0)` in the
   second step. Keep the background everywhere else.
   Fix the player's coins once, using the common bound in
   [Machine §4](Uniform2754WorkerThreeMachine.md#4-same-q-including-the-final-verifier).

For each fixed pair these placements have the required table
law. In the coefficient family the installed indices are
distinct and specified independently of σ. All the extensions
of this array are ordinary independent words. The remaining
placements replace a different ordinary word at each site by
an independent uniform word. This argument also explains why
this direct proof can leave **all** nonseed bottom addresses
fixed as physical cells. It needs no exposure rule for them.

For the fixed sources consider the set of pairs that give
`All`. If nonempty they give one public key and one returned
string per message, common to that entire set. Here are the
details under the call and memory premises of the signer notes.

* At HT3 and every reached upper tree the coefficients agree
  by index, so the starts agree, then each full chain, tip,
  join and callback agrees in order. The latter packets all
  use unchanged addresses outside §1. This is the induction
  of [Changing the base §3](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key)
  with all ordinary upper cells fixed. The signer's HT3
  comparison to its own key generation in
  [Signer visit §2](Uniform2754WorkerThreeSignerVisit.md#2-a-common-top-and-the-key)
  gives the common ordered pair and hence the common key.
* For a given message the seed block can move, but its reply
  is the common word at that message. The starting salt, the
  top mark and both empty histories agree. At each scan the
  message packet and reply agree. The tests therefore give the
  same skip, or the same paid tuple and digest fields. The
  preceding upper induction gives equal completed decisions
  and path data, including at a miss.
* On reaching the lower rows, the first call at each row-45
  site has the common prepared reply. The capture at degree 35
  takes the first two **reply** words, with zero high bit, as
  shown in [Lower inputs §2.2](Uniform2754WorkerThreeLowerInputs.md#22-generated-loop-and-memory).
  Even a cut at 35 gives identical data. Continue in decreasing
  degree and then decreasing row. Equal child values and fixed
  nonseed table entries give equal captures and endpoints.
  The menu, root callbacks and path then agree by the same
  cache and pointer induction as Lower inputs §§3–5.
* On a retry use the frame reset in
  [Signer visit §§3–5](Uniform2754WorkerThreeSignerVisit.md#3-induction-at-the-scan).
  On issue its §5.2 identifies all the last writers from the
  common records. This proves equality of the returned bytes.
  The comparisons are between completed successful signs, so
  neither equal elapsed time nor equal behavior of an
  interrupted invocation is presumed.

### 3.2 A list independent of the sampled pair

If there is such an extension, take its common public key and
its entire response function on messages. If none exists use
an empty list. In the nonempty case use
[the public tree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottomDriverRaw.lean#L31-L47)
with these sign replies and the table of §3.1 **before** the
three placements, including the independent backgrounds.
Stop after q actions or on completion. This defines J₀ as in §2.
The existence test ranges over all pairs. It does not test the
sampled pair.

On `All ∧ E`, the winning public computation fits in this
horizon. Indeed the three-call key floor and one-call sign
floor of [Issue log §3](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table)
give the event count in Machine §4, including every repeated
sign and the final verifier. Compare commands up to the
**first** public read of a genuine placement. Every earlier
read has the unchanged reply. Every earlier sign has the
common reply. With the same coins the next command therefore
agrees up to and including that read, before either answer is
used. The list has a match. Averaging (1) on the original
product gives (2). In the empty case the left event is empty.

This argument gives a standalone reference bound. J₀ need
not equal the number of such reads by the priced reader.
In particular one cannot substitute J₀ in that reader's bill.

## 4. Payment on the actual comparison

Use the installed experiment and the **unfiltered** serviced
history of Deep read. At each usable k draw the nonreader data
and the reader data of that experiment, including the tape d.
Run the serviced tree to the same horizon q. Use J and I of §2
on this history. Count the verifier suffix too. We allow a fee
on that suffix even if only an earlier player event is needed.

### 4.1 Why the list can be fixed first

One can hold fixed all the independent sources of this run
except the key halves.

* The higher inputs, including the chosen key and the masks,
  use the indexed coefficient array and the ordinary upper
  answers. The definitions by possible extensions range over
  the two halves as well. The physical block statuses, the
  chosen k and the test for usability are determined without
  their sampled values. See
  [Deep read §2.1](Uniform2754WorkerThreeDeepRead.md#21-the-independent-sources).
* The remaining normalized records, prepared labels and
  functions, message starts, fibre data, options and tape have
  the same law at every pair. In particular the prepared seed
  **replies** are independent of σ. The placement at a physical
  address may vary with the pair. Integrate out the unused
  free words before this comparison. Their index set can
  itself vary.
* Induct over the entire service, including histories that
  will later be discarded. At a first read of the salt or
  coefficient form the background is returned for **every**
  candidate. At a first bottom seed read the response is d at
  the current step. Earlier public answers are cached. The
  remaining responses, lookups, grants and sign payloads are
  functions of the common sources and history, by
  [Deep read §3](Uniform2754WorkerThreeDeepRead.md#3-a-service-that-can-run-before-the-tests)
  and its §5.1. Any replacement higher service must retain
  this independence. Neither a test result nor membership
  in `All` is a branch of the service.

Thus the whole list is fixed on the product of key halves.
In particular, at each usable k,

    Pr[I | k] ≤ E[f J | k].                                      (3)

The change of order here is essential. For the input estimate
the tape too is fixed as the halves vary. For the reader
estimate the observer is fixed first and its current tape
word is still fresh. There is no conditioning of (3) on
whether the previous answers agreed.

### 4.2 Which real paths are included

Couple to the destination by the single permutation in
Deep read §3.3. Keep the public prefix through each **command**
and compare replies separately. If a genuine read occurs
before the first unequal reply, or provides that very reply,
it is a read on this list. Its first use on the common prefix
has the same fields and forces I. This conclusion also holds
if the background happens to equal the genuine word.

If some reply disagrees strictly earlier, take that first
disagreement. It has its own comparison case. In particular a
different earlier sign cannot be ignored when comparing the
locations of the next reads. If there is no command agreement
at the start, the setup also needs its own case. No inclusion
in I is claimed after a divergence.

More explicitly let W be the retained win indicator on the
destination. Let R cover all comparison cases outside the
reader, including any unresolved earlier discrepancies.
Let U count the other input events, and B be the union of
reader output hits and the digest signal. Suppose the remaining
comparison establishes that a win outside R with U=0 and
B false needs a genuine public read on the common prefix
in the sense just proved. Then

    W ≤ 1_R + U + 1_B + 1_I,
    E[W | k] ≤ Pr[R | k] + E[Σᵢ gᵢ + 1_B | k].                   (4)

Here the other input estimate is
`E[U | k] ≤ E[Σᵢ gᵢᵒ | k]` on this same service. At the
first reads of §1 set gᵢ=f and at their repeats set gᵢ=0.
Use the other gᵢᵒ elsewhere, with zero other fee and false
output test on the three forms. This gives
`Σᵢ gᵢ = f J + Σᵢ gᵢᵒ` exactly. If using the input sum in
[Deep read §4.1](Uniform2754WorkerThreeDeepRead.md#41-the-input-observer),
**retain its existing seed rows once**. Those rows already
supply this part of (4).

The same proof bounds just the event of a genuine read on
the common prefix without any assumption about R, U or B.
For a win with a genuine read later than a paid discrepancy,
one takes the earlier case once. This explains why the full
q f from (2) is never added.

## 5. The same reader and the same slots

A [snapshot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754MeterVariableFee.lean#L55-L68) contains the raw
command and reverse history when present. On an ask, check the
current address and whether it already occurs as a public ask
in this history. Indeed [cached](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottomDriverService.lean#L25-L28)
skips issues. [Service.next](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottomDriverService.lean#L43-L53)
records every public ask, even on a cache hit. In the
lookup representation erase the sign data as in
[Lookup §4](Uniform2754WorkerThreeLookup.md#4-replay-at-the-same-indices). This leaves
all ask addresses and their order unchanged. A first read on
a form in §1 is therefore an unframed action on which the rule

    input fee = floorQ,     output test = false

is a function of the snapshot. It needs no hidden equality
flag. It is defined on unreachable snapshots too. Use the
ordinary idle rule on a missing entry, a frame or a sign.
The equality of these snapshots with the ones reconstructed
for the reward follows from
[states_from_terminal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754TransportBottomDriverRecoveredStates.lean#L41-L49)
and Lookup §5. In particular resetting `otherBad` there
does not edit the history.

For the variable-fee reader, [floorQ](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Windows93.lean#L14)
and [the menu constants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754Menu.lean#L93-L94) give `0 < f < c`.
Thus the displayed branch satisfies all four fields of
`Charge` after the test and fee. Holding the coordinate map
unchanged, use [Var.posted_pay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2754MeterVariableFee.lean#L408-L416)
for the joint charge. This is the generalization described
in [Reader fees §§1–3](Uniform2754WorkerThreeReaderFees.md#1-statement).

For a reader with linked tests use
[actionTable2752 row 6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2752FinalPExtMeterRates.lean#L71-L91),
which is `⟨1, floorQ, 0⟩`. Use the false mark and preserve
the memory of pending links on this branch. No such link is
a seed request by the headers of
[Reader links §1](Uniform2754WorkerThreeReaderLinks.md#1-statement) and the three low
bytes in §1. On a repeat one may use row 0. Both rows satisfy
[the policy conditions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2752FinalPExtMeterBaseB.lean#L48-L76)
for every incoming credit e. They consume one slot, since
`1 ≤ e+1`, and leave exactly e slots in reserve. Incidence is
zero. This change assumes the other branches already implement
their required memory updates and makes no demand on the
order of first reads of other packets.

In [rewardExt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2752FinalPExtMeterBaseB.lean#L97-L121)
the fee is the sum over precisely these reconstructed choices.
The mark can never fire on the seed branch. Use
[ExtMeterB.posted_pay_ext](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Uniform2752FinalPExtMeterBound.lean#L484-L500)
in this case. As in the ordinary version the hypotheses include
the safe tree, quiet game, timed channel family, the row and
the specified digest law. Apply **one** posted estimate to the
joint reward on the right of (4), then average over the other
data. There is no separate seed alarm in the hit indicator
and no second call to the posted estimate.

This proves the player-path payment on the stated route.
The reader theorems do not construct the full joint service
or prove the remaining cases R. The all-message deletion and
the installation bias are still taken in the order of
Issue log §§1–2. In particular (4) does not establish a
bound for all of `Screen.small` in the
[older interface](https://github.com/bramcohen/shrincsplus-ring-golf/blob/20a8512f0cdd4015722393ccec34f2b6d7fd4c53/src/Alias29ColumnScreen.lean#L39-L46).

## 6. Reproduction

Run `python3 -IB scripts/Uniform2754WorkerThreePlayerPath.py`
from this directory. The script checks the exact rational
rates for rows 6 and 7. It enumerates 111,111 lists of length
zero through five with two coordinates of size three.
Of those, 44,148 repeat a candidate between the two
high-coordinate families. It also checks 2,048 small cases
where the first possible disagreement is allowed to depend
on the entire pair, including equality at the boundary.
These are finite examples of the count and inclusion.
The universal arguments are §§2–5. No new Lean build.
