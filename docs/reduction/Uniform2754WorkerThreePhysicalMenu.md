# Sampling the actual owner search and its HT0 offers

Paper proof for K = 5713. Use
[Changing the base](Uniform2754WorkerThreeRebase.md)
for the normalized physical owner subroutine Rₚ,
[Opening grant](Uniform2754WorkerThreeOpeningGrant.md)
for the permitted lower values and
[Reader fees](Uniform2754WorkerThreeReaderFees.md)
for the price. Lean references are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.

## 1. Statement

Here is a direct version of the local sampling and
reader argument for the **physical bit** of Changing
the base §4. It has no premise comparing an auxiliary
search to the signer. Include in the random block at
a place every owner join and **every HT0 draw**, so
that the fresh answers needed in descent are paid on
the same history.

Fix higher data as in §2. Use the actual status sₚ
from the isolated owner search. Work on a nonempty
class of the full status vector. A place is **active**
when its physical bit is one and no two examined
indices at the same quarter or half site and degree
have the same retained label. This last test is on
the actual prefix, through the successful return.
It is made inside the status class. In particular
the keep mask uses sₚ regardless of activity.

* At an active place, conditional on the record below,
  the 46 selected labels per owner have independent
  laws, each the ordinary label law excluding at most
  24 fixed values. Every allowed choice gives the
  same selected pointers, the same accepted HT0 word
  and exactly the prescribed examinations. Every
  unexamined cell remains free at its resulting address.
* At an inactive place one can still answer every
  menu query without access to the actual row-two
  zeros before release, except for a genuine quarter
  request with missing operands. This includes vetoes.
* On a common public path the service pays at most
  one middle input fee per query. At an active place
  the test on a fresh word has probability at most
  m for a ring call, 2m at a tip or join, and
  `128070/2^144` at an HT0 draw. Here m is the largest
  atom of C. These tests give the implication from
  equality of the submitted HT0 word and carry down
  to both genuine row-two operands, subject to §5.
  In particular repeats of a public query never
  supply a second independent word.

The outstanding quarter input fee is specified in §4.
The cost of a **sign** at an inactive successful place
is a separate issue. The first-visit estimate of
[Repeated menu labels](Uniform2754WorkerThreeNonceRisk.md)
applies there under its stated prefix conditions.
No failure probability, upper verifier implication
or aggregate payment is assumed in the sampling proof.

### 1.1 Inputs to the physical comparison

The following inputs delimit the argument.

* In (4) the lookup and fibre draws are independent of
  the hidden labels x given k. This concerns the source
  of the draws. The reader can choose which entries to
  use from its history.
* At an active p, every signer read inside Bₚ must
  use a prescribed cell of the record. [Changing the
  base §4.1](Uniform2754WorkerThreeRebase.md#41-equality-through-the-reached-prefix)
  treats paid visits. A use on a longer trace needs
  this input on the rest of that trace as well.
* Section 5.2 uses agreement of the selected path with
  the issuing visit and the grants available at its
  lookup. In particular a later grant cannot supply
  data to that visit.
* The physical draw headers 260, 516 and 772, and the
  exclusion of (1) from higher judges and final key
  calls, are machine inputs to §2.1. The disjointness
  lemmas for `Wire.upper` apply once the packets have
  been identified.

## 2. A larger independent block at p

### 2.1 The addresses

Work at the packed
[places](Uniform2754WorkerThreeStatus.md#42-a-joint-failure-moment).
In addition to Lₚ of Status §4.1 use all packets

    Wire.upper p ch x y,                                           (1)

for the [two channels](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsUpper.lean#L9-L28)
and all their arguments. Call the union Bₚ. By
[`upper_unique`, `upper_ring`, `upper_root`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsUpper.lean#L66-L84)
and the position tests of Status these blocks are
pairwise disjoint. They include the following.

| Use | Header | Operands used by Rₚ |
|---|---|---|
| Quarter or half | Low byte 231, row 1 or 0 | Ring inputs of Lower inputs §3 |
| Owner tip | Kind 5, low tag zero | Ordered half zeros |
| Owner join | Kind 6, low tag zero | Two ordered values below `2^128` |
| HT0 draw | Low twelve bits 4 | Final two ordered values below `2^128` |

For the last two rows see
[Changing the base §4.1](Uniform2754WorkerThreeRebase.md#41-equality-through-the-reached-prefix).
At the lowest owner join the height in (1) is zero.
An HT0 tree's **own** offers are for HT1, outside Bₚ.

Remove (1) from the earlier data in Changing the base
§3. All upper steps determining the inputs to Rₚ still
work, since they stop before its launch. In the
existence definitions there, allow **every** completion
at (1) as well. A reached upper tree uses its own
group, chain, tip and join headers, the upper judges
use layers 1 through 3, and the final key calls have
different headers too. None reads (1). For example
the other draw layers have low twelve bits 260, 516
and 772. Thus the same higher carry tₚ and the upper
failure sets are fixed whenever required there. More
generally the following argument uses only fixed
inputs to Rₚ and the independent block law, so can
also be applied after a further change of coordinates
giving these properties.

Use (1) of Changing the base on the quarter sites
`0≤i<4n` at p. All other quarter sites may be left
fixed. This restricted switch is still a disjoint
product of transpositions. Exactly these 4n sites
can supply inputs to the physical computation.
Work in the resulting zero-base coordinates, reverting
to the actual addresses when answering requests. The
raw words in each Bₚ are independent uniform, conditional
on the higher data before learning the statuses. Indeed
their tags separate them from every installed coefficient,
seed, digest and deeper row by Status §2 and the
[deeper row field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L13-L31).
For ring versus deeper a common low byte 231 requires
the row check at bit 90. The two classes have row ranges
0–1 and 2–45.

### 2.2 Conditioning on the physical statuses

Use (2) of Changing the base with D fixed at the earlier
stage just described. Rₚ on a given block sees the
fixed tₚ and all its responses within Bₚ. In particular
sₚ and activity are functions of this one block.
Consequently (3) there still holds, with the probability
at p now also integrating (1). Given a status vector
of positive mass, draw the blocks independently,
each uniformly on its status set. This follows by
restriction and assembly, since the sizes of these
sets multiply. This proof includes unsuccessful
searches without making any claims about the uniqueness
of their examined values.

The rest of the sampling can be performed separately
in each block. Draw the activity with its true conditional
mass. Skip a branch of zero mass. A success with
a repetition remains a success for the mask and
takes the inactive branch here. There is no assumption
that such a branch has small conditional mass.

## 3. The law of one block

### 3.1 An active record

Follow Rₚ on a fixed active block, from the cleared
flags to its successful return. For each owner the
tip indices form an initial interval, with the half
and quarter indices at each site given by the two
uses of P in
[Lower inputs §3.1](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs).
Call an index examined if its record was filled in
this computation. Each such record is filled once.
A live hit reuses the endpoint and links, and does
not call the chain again. A new tip still makes
exactly one owner-root call. Include both passes,
all discarded entries and the actual order.

The selected pointer tree has one entry for every
owner by [Selection §5](Uniform2754WorkerThreeSelection.md#5-selecting-at-the-root).
At owner z with selected entry i, take P(i) to specify
the selected index at each half. Apply P again at each
of these indices to get the selected nonce at its
two quarter sites. Keep as variables the following
labels x, each retained by C.

| Site per owner | Degrees of the selected index |
|---|---|
| All four quarters | 0 through 7 |
| Both halves | 1 through 7 |

This is `4·8+2·7=46` variables per owner. The two
selected half zeros are fixed. At each variable j
put Eⱼ equal to the labels at the **other examined
indices** at that same site and degree. Its size
is at most 24 by the caps. For the label law ν of
Repeated menu labels §2 write

    X = ∏ⱼ (A ∖ Eⱼ),          A = {0,…,131·2^121−1}.

Use this record.

1. Keep the chronological demands, cache index
   references, pointer operations, entry values in
   the heap, comparisons, control results, selected
   indices and the positions of all calls. For
   chain calls keep the symbolic name consisting of
   row, site, index and degree. Omit their numerical
   operands and answers here. Omit the scratch state,
   capture contents and numerical values of the
   variables, wherever used. At a cache link keep
   its target record index, independently of that
   target's contents.
2. Keep the C labels for the remaining examined
   chain outputs, including every half zero.
3. At owner roots, joins and draws keep the packets
   and their **whole** answers, using one word per
   distinct packet. These packets are independent
   of x within the class, as proved below.

This record is defined by the actual run. The use
of symbolic names in 1 matters. For example, the
input to an ordinary half can involve a selected
quarter zero in one argument. That packet cannot
be frozen at the representative.

### 3.2 Exactly the blocks of this record

For x in X form the complete array of examined
labels by inserting x into 2. At every chain call
use the following addresses in normalized coordinates.

| Name | Address data beyond the site and degree |
|---|---|
| Quarter at seven, index v | Nonce v and zero base pair |
| Quarter below seven | Label one degree higher at that v |
| Half at seven, index h | Ordered quarter zeros at P(h) |
| Half below seven | Label one degree higher at that h |

Call each chain packet so obtained a prescribed cell.
Also prescribe all the distinct packets in 3.
A block has this record with variables x **iff**
it gives the indicated C label at each prescribed
chain cell and the indicated whole answer at every
cell of 3.

First, the cells are distinct at each x, apart from
the repetitions already merged in 3. The fixed
labels in 2 were mutually distinct at their own site
and degree, and insertion from X preserves that
property for the whole examined list there. For
unary steps this separates the next inputs across
indices. For a half pair the ordered pairs P(h)
are distinct, so at least one of the two quarter
zeros differs. For a quarter pair the nonce itself
separates the indices. Use
[`Ring.unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L36-L56)
and §2.1 to finish the separation. The number of
prescribed cells is constant over X.

Necessity follows by reading the actual operands in
[Lower inputs §3.2](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant).
For sufficiency, start at the common clear and run
the induction of Changing the base §4.1 on the
record's chronology. At a new entry the same END
and frame give the same owner and index. At a miss
the quarter starts at its prescribed nonce cell.
Induct from seven to zero on the fixed or inserted
labels. The two resulting zero labels, also on a
cache hit, supply the prescribed half pair, so the
same induction gives the half outputs. Record links
and flags agree. The possibly different stored cuts
do not enter a later comparison. **Every half zero
is common**, so the root packet in 3 is unchanged.
The supplied answer gives the same heap entry.
Then a join or offer has the same arguments and
reply as before. Thus all duplicate tests, reuses,
filtering, callback decisions and pointer selections
agree by induction, including on earlier declines.
There is no new demand after the same return. The
given block therefore has this record and is active.
No unused answer has entered the argument.

### 3.3 Counting and full answers

The preceding equivalence shows that the sets for
different records and different x are disjoint.
Indeed one recovers the record and then x by running
Rₚ, even when changing x has changed the addresses
of the prescribed cells. Every active block belongs
to one such set. The mass of a specified record and
x in an unrestricted block is

    (∏ⱼ ν(xⱼ)) · (∏ᵣ ν(aᵣ)) · 2^(−256 b),                          (2)

where r ranges over fixed chain labels aᵣ in 2,
and b is the count of distinct packets in 3. This
uses independence at the distinct addresses for
that x. Normalization over x gives the law

    ∏ⱼ ν(xⱼ) / (1−ν(Eⱼ)),             x ∈ X,                       (3)

with the quotient inside the product. Every factor
has positive denominator since `24m<1`. There is
no conditioning on unexamined columns in (2).
For example, excluding a repetition later in a
hypothetical full list could introduce additional
constraints and is unnecessary.

Draw the record proportionally to its mass within
the active branch. Conditional on it draw (3).
At each chain output use an independent uniform
full word conditional on its C label. For a variable
prepare such a word at every allowed value before
sampling x and use the entry indexed by xⱼ. All
other words on the complement N of the prescribed
cells are independent uniform. This realizes (2)
by counting each fibre. In particular changing a
raw word while retaining its chain label cannot
modify the recorded chronology. The projection in
[Lower inputs §6.1](Uniform2754WorkerThreeLowerInputs.md#61-what-holds-before-assuming-a-good-auxiliary-draw)
is the only use of its bits there.

At fixed record and x return to the physical bank.
Use the actual base on the quarter pairs, the
displayed addresses otherwise. The restricted
switch of §2.1 maps the complement onto the new
complement bijectively. One may therefore just
draw independent uniform words **there**, without
accessing an array indexed by an unreleased base.

### 3.4 An inactive record

Take all cells at this place except quarter pairs
of degree seven at the 4n sites. Among those pairs
also take the five genuine cells at each site.
On the normalized table this means zero operands.
Record the whole words on this fixed set, with the
genuine replies indexed by site and nonce. The
selection rule and both class tests are determined
by these words, since Rₚ makes no other quarter
requests. Thus the remaining quarter cells are
free even conditional on the record. Draw the record
with its true law in this branch and again use an
independent uniform word on every free cell. On
returning to the physical bank the five words go
to their genuine operands. The free cells are
exactly the other pairs at those sites.

This case proves a sampling statement also for
failed searches with an answered good offer. It
does not assign a selected tree to them. It
allows the answering service to read all nonquarter
words of this block. In §4 the service still cannot
use a genuine row-two operand without a release.

## 4. The service and its input tests

Use [Lookup](Uniform2754WorkerThreeLookup.md) on the
physical status key. Only the reader with the enlarged
internal history and the projections of its lookup
transitions are needed. Take its deterministic channel
rules directly. There is no need to form a Lean `Spec`
from a physical status or identify it with `Success`.

Keep all fixed records and prepared arrays of §3 across
steps. Use these access rules, including in every other
part of the service.

* At an active place expose x only at the locations
  in the projection of
  [Opening grant §5](Uniform2754WorkerThreeOpeningGrant.md#5-release-on-the-two-owner-rows).
  Use the closure just before an ask. At an issue
  include the processed ticket before preparing
  the payload. A word indexed by the value at j can
  be read for the actual j only once j is exposed.
  Neither the sign nor a read can look up that value
  by any other means. The inactive records have no x.
* At every place expose row-two zeros only through
  the same closure C on the full location space.
  The actual base used in the permutation is private.
  The records are supplied in normalized coordinates.
* No response uses the words on the free sets N
  or future tape words. Apply the access rules on
  **all** service histories, also in cases for which
  there will be no comparison to a real response.

Use the same chronological history including the
verifier as in
[Local reads §2](Uniform2754WorkerThreeLocalRead.md#2-a-serviced-history).
At a repeat use the public cache. At a first read use
the following rule. Index the tape d by the current
step s.

### 4.1 Quarter pairs

At a quarter pair in the 4n sites, if either row-two
zero is unavailable, return d(s) at once. In particular
do not inspect whether the packet agrees with the
genuine address. This applies to **every** nonce,
also on inactive blocks. Otherwise compare the two
genuine operands and the index. On a prescribed
address return its word, and on any other address
return d(s). The prescribed word is available. If
its label is a variable, both children in C imply
its release by the join rule at degree seven.
On an inactive block the indicated five words are
already in the record.

The required input event is equality to the actual
zero of the operand on the **first** missing side,
left to right. At every first quarter read with
such a side, any match to the genuine packet
implies this event. It will require a bound from the
law of the lower rows.

### 4.2 Middle calls

On an active block, at a unary or half-pair packet,
scan the appropriate examined indices in the
record. At an index skip the comparison when an
operand for that index is a hidden variable.
Otherwise compare the full address using the
available inputs of §3.2. If a match occurs use
the prepared word. If none occurs use d(s).
There is at most one match by §3.2. On a matched
variable output the unary or join rule of C
already grants it. A selected half zero is fixed.
Every unselected output is fixed even if the
operand arrived via a selected index.

Here is a single test covering all the comparisons
skipped at a query. Use only a first read on an
active block and an actual site there. In a unary
packet require the ordinary unary format. At a
half pair require its pair format with nonce zero.

1. For a unary query, if the selected label one
   degree higher is hidden, test the packet's
   live operand against it. Otherwise no test.
2. For a half pair, look at its two quarter sites.
   Call a side eligible for testing if its selected
   quarter zero is hidden and the supplied operand
   is **outside** its Eⱼ. Test just the first
   eligible side, if any, against the corresponding
   selected zero.

A test is live if a comparison is called for in 1
or 2. A hit means equality. At an actual match
to a skipped packet, some operand is selected and
hidden. Its value lies outside Eⱼ by (3), so in
the pair case at least one side is eligible. At
a matching packet any eligible side must use
the selected index, since **every other examined
index** at that site gives a label in Eⱼ. Hence
even the first eligible side gives a hit. For the
unary case this is immediate. The test only observes
the path. Its outcome is never used by the channel.

In particular it would be unsafe to test the first
hidden side in 2 ignoring Eⱼ. The queried pair might
have used an ordinary quarter there and a hidden
selected quarter on the other side.

Put `γ=m/(1−24m)`. At each step s, with k the
physical status key,

    Pr[middle hit at s | k] ≤ γ Pr[live at s | k].                 (4)

Fix the records, all other independent data and
the entire tape, including the reader lookups and
fibres when these are drawn independently of x
conditional on k. Integrate out the free words.
Fix every variable except xⱼ. Whenever j is the
test chosen before s in one run, it has been
hidden at every earlier step by monotonicity.
Changing its value within the allowed set hence
changes no earlier response. Indeed by induction
each ask sees the same available inputs and each
earlier processed issue adds the same ticket
without exposing j. All prepared entries used
are common. The current request, live status,
chosen side, Eⱼ and guessed value stay the same.
Thus on this fibre either j is never chosen or it
is always chosen against one fixed value. In the
latter case (3) bounds the hit probability by
`m/(1−ν(Eⱼ)) ≤ γ`. Sum over j and the conditioning.
There is just one test across all places since a
packet fixes its place, site and row. This gives
(4) on the whole law, without conditioning on a
clean service history or a win.

### 4.3 All remaining cases and the destination

At every other active-block cell use its recorded
word if prescribed, d(s) otherwise. Every remaining
prescribed cell has fixed address by §3.1, including
an HT0 draw. For remaining inactive cells use their
recorded full words. This accounts also for unusual
index or operand patterns in Bₚ.

At fixed data, including all x and lower operands,
take the union of the free sets N in actual addresses.
It is an independent product by §3. The current
request is determined by the strict tape prefix.
Thus [Replay law §6](Uniform2754WorkerThreeReplayLaw.md#6-a-fresh-public-word-at-a-previously-unexamined-packet)
sets the destination answer to d(s) at every first
read on this union, with unchanged joint law. For
clarity, at a step with such a first read, exchange
that unused word and d(s). From the new table and
exchanged tape reconstruct the old tape from left
to right. At each step the reconstructed prefix
gives the request, and the fixed data decide
membership in N. Distinct first reads give distinct
cells. This proves bijectivity. The argument works
in one application with additional disjoint
independent free coordinates provided the whole
service has the same access properties.

Every prescribed word is untouched. Thus the
destination has the same status, record and
variables, and it has the original conditional
law at this key. Free cells always received d(s)
in the service. At a prescribed cell agreement
follows from §§4.1–4.2 unless a named input
event occurred, and is automatic at the remaining
cells. This proves **full reply agreement** at
each of these first reads off the input events,
then on repeats by the cache. An internal signer
read supplies no public cache entry.

## 5. Output tests and descent

### 5.1 One test at a first read

On active blocks take the following targets from
the record and x. For a first read on N of the
indicated form test the current tape word against
the target. On a prescribed cell or a repeat use
no output test. The tests are internal to the reward,
which can compute N and the selected labels from
the fixed data. The answering channel still has
only the access of §4.

| Request | Target test | Input fee when live | Output probability bound |
|---|---|---:|---:|
| Quarter pair | C equals selected degree-seven label | m | m |
| Unary or half pair | C equals selected label at the output degree | γ | m |
| Owner root or join | M equals selected entry at this site | 0 | 2m |
| HT0 draw | Decodes at tₚ to the accepted word of Rₚ | 0 | `128070/2^144` |

Take the quarter input fee under the missing-side
condition of §4.1 on **both** branches, with no
output test required on the inactive branch.
Elsewhere in Bₚ take zero charges unless specified.
At a prescribed cell the live input fee is still
available. All packet types in the table are
unframed. A framed query has low byte 3. There
is at most one matching type by §2.1, with site
and degree or channel uniquely decoded. For a
degree-seven quarter, use the same selected
target for *every* nonce at the site. At a join
use the indicated height and index. No test is
needed at indices or forms outside the actual
physical site ranges.

The first three probabilities are those in
[Reader fees §5](Uniform2754WorkerThreeReaderFees.md#5-exact-rates).
In the last line the word is screened and the
target carry is in range by §3.2 and the actual
callback. Use [`accept_card`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752DrawCount.lean#L53-L64)
for equality with that word, exactly as in
[Upper cuts §5](Uniform2754WorkerThreeUpperCuts.md#5-from-rank-to-the-incoming-pair).
The count is `2^112·128070` out of `2^256`.
Thus `128070/2^144 ≤ (256/131) f` since
`128070 = floor(2^24/131)`. Every pair of rates
satisfies Reader fees (1). In fact the middle fee
may be increased to `(1+2^−60)γ`. To check this,
use m of §1 and
`m/f ≤ 128/131+2^−57` by rounding the 64-bit limb.
Since `24m<2^−123`, `γ/m ≤ 1+2^−122`.
Both `(1+2^−60)γ ≤ f` and
`(1+2^−60)γ+m ≤ (256/131+2^−51)f` follow.

These probabilities are for a fresh independent tape
word at the current step. Earlier observations can
change every later request. The hit test at step s
uses just its pre-step observation and d(s) at fixed
auxiliary data. The proof therefore uses Reader fees
on the complete serviced history, with (4) integrated
over it. It makes no uniformity assertion about a
word after learning that a comparison succeeded.

### 5.2 The ordered pair and all the way to row two

Take a successful verification on the common path
at an active place p. Assume the submitted HT0 draw
decodes at **the same tₚ** to **the same word** as
the accepted draw of Rₚ. Assume the earlier comparison
has synchronized the public path and grants, that
none of the middle or quarter input events happened,
and that none of the output tests hit. At a request
on the path use its first public read, including
earlier player reads. By §4.3 the word in question
is its destination answer.

1. The submitted draw packet is prescribed. Otherwise
   the word is d(s) and the last test in §5.1 hits.
   Thus the packet occurs among the draws of Rₚ.
   Its answer passes the judge by the word and
   carry hypothesis, as in Upper cuts §5. By
   [Changing the base §6](Uniform2754WorkerThreeRebase.md#6-the-last-good-packet-and-the-release-time)
   it is the selected packet. Read both ordered
   operands by `upper_unique`.
2. At every selected parent on the submitted path
   with the selected output M, a packet outside the
   prescribed list would hit the output test. A
   prescribed packet completed an examined entry
   at this very site, including possibly a discarded
   entry. By
   [Selection §6](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part)
   a match to the selected value identifies the
   selected entry. A reuse keeps the previous
   pointer and packet. Read back both ordered
   operands. Apply this through all owner joins and
   the owner tip as in
   [Lower descent §2](Uniform2754WorkerThreeLowerDescent.md#2-down-the-selected-owner-tree).
   At a tip the same argument with the actual kind-5
   packet fixes both full half zeros. In particular
   every matching site here uses **exactly** the
   physical examinations.
3. At a ring call with the selected output, the
   packet is prescribed by the first two tests.
   At that site and degree the retained labels are
   distinct across examined indices. Thus the packet
   is the selected one, including its inputs and any
   nonce by `Ring.unique`. At a middle call the
   required selected inputs are available before
   the first read, since a skipped matching candidate
   would give a hit by §4.2. At a quarter pair both
   genuine children are available by §4.1. Use
   monotonicity of C separately from the time of
   each first read.
4. Apply the induction of
   [Lower descent §4.2](Uniform2754WorkerThreeLowerDescent.md#42-undo-the-two-rows)
   using 3 directly. This proves equality of F2, F3
   and F138, and membership of the required marks
   in the final closure with the sole half-zero
   waiver there. Both ordered row-two inputs are
   genuine and both belong to that closure. The
   owner quotients were fixed in step 2.

This implication does not assume the submitted ticket
was issued. It uses the actual selected tree for the
submitted owner and turns. On any issue at p that
same tree is available by Changing the base §4.1.
At that lookup use the newly granted cuts as in
[Opening grant §5.1](Uniform2754WorkerThreeOpeningGrant.md#51-forward-closure-and-grants)
to compute F2 and F3, using the fixed half zero at a
zero half cut. F138 and the owner path are fixed by
the record. On failure of sₚ there is no such lookup
on a compatible kept prefix. These facts identify the
local payload and the local part of descent. They do
not supply the upper words, the deeper row values,
or a reason for the verifier to be at an active place
with the required HT0 word and carry.

## 6. Reproduction

From `docs/reduction` use Python 3.11 or later with
assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreePhysicalMenu.py
```

[The check](scripts/Uniform2754WorkerThreePhysicalMenu.py)
takes every nonempty tip prefix of each physical cap.
Collect the possible pairs of examined half-list length
and selected half index at either side, retaining one
copy of each. There are 325 such pairs. At each of the
two quarter sites, name its distinct zero labels by
their indices and use one more name for a value absent
from that column. The rule only compares within a
column, so this covers the required equality cases.
Use all four hidden-side patterns, even if an actual
closure forbids one. Of 36,260 cases, 4,867 are
matches to skipped pairs. The test in §4.2 finds
all of them. Testing the first hidden side without
the exclusion condition misses 1,038. The program
also checks the five rate pairs of §5.1, counting
the increased fee separately.

These checks concern the rule and the arithmetic.
The conditional sampling, physical replay, step
estimate and descent are paper proofs.
