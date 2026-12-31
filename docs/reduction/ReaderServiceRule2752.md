# R6 — the rule on histories and the linked reserve

Supplement to [ReaderService](ReaderService2752.md) §§2,4 for the
2,752-byte suffix. Freeze its preparations before the tape. Use the
same rule in the ticket channel and the suffix service. All tests
below use data fixed before the current response, except the mark
predicate's final argument.

## 1. Grants computed from a history

Unpack a reverse history by truncating to its newest h−4 entries
after the padding prefix. Fold over the processed issue entries,
retaining each supplied ticket, even alongside an absent option.
Reject absent or out-of-range tickets for routing. For a valid one
apply Draw2754P.read and the packed place route of
[OpeningGrant §§1–3](Uniform2754WorkerThreeOpeningGrant.md). Insert
the lower ticket into that place's finite set. For a sign include
the current ticket in this fold before constructing the response.
For an ask use the strict past. Do not use a future issue.

Take the finite closure C of the primitive sends there under unary
and two-child rules. Equivalently iterate adjoining all consequences
until unchanged. A strict step enlarges the set, so the number of
locations bounds the iterations. Project at active places as follows.

    quarter (o,α,β,e) iff (1,4o+2α+β,e) ∈ C,  e=0…7
    half    (o,α,f)   iff (0,2o+α,f+1) ∈ C,  f=0…6

Use the empty projection elsewhere. The next degree supplies each
unary closure, and the two quarter zeros supply the half top.
Thus this projection is forward. By monotonicity of the closure,
union of the old release with the new projection equals the new
projection, even for repeated tickets. This proves by induction
that computing it afresh agrees with persistent grants. Deep
availability uses C itself. At a valid active place with all four
higher records and screened words, open each path column at cut
b=T−D and its full replies at degrees strictly above b. Union by
index over qualifying tickets. Endpoints remain available. This
test uses only status and record data. The actual empty-coordinate
channel may keep grant false because its annotated history recovers
these same sets.

For the current sign return the absent original option on any
missing requirement. Otherwise construct the vector of
[DeepRead §5.1](Uniform2754WorkerThreeDeepRead.md) by the following
indices. Use the current salt and active degree 13+D₄₆ at fields
0,1. Use the opposite half and quarter at cuts D₀,D₁ at 2,3.
For j=2…45 use the opposite site at degree Dⱼ at j+2. Copy the
four cut vectors at offsets 48,69,91,112 with lengths 21,22,21,22.
Write the layer nonces at 134…137, quarter nonce at 138, opposite
top quotient at 139 and four opposite tip quotients at 140…143.
Traverse HT3 down to owner, predecrementing from 180 for each
ordinary sibling quotient in path order. The counts
(7−b)+8+(9−a)+8+(4+a+b)=36 end at 144. Apply the unsigned range
and split pack tests, returning absent on failure. Encode the ticket
along with the result on every branch. On unsupported histories
default missing fields to absence. The availability of the demanded
cuts follows from the current grant and the primitive sends, given
the selected-record identification of OpeningGrant §5.

## 2. Reads and classification

Handle the cache and frames as in ReaderService. At the padding
query give the fixed background word. Implement
[rule](../../src/Uniform2752CoupledDeepRule.lean) on other unframed
first reads. For deepAt, skip seeds and missing inputs first.
Only with all inputs present compare both generated operands and
return the lift on equality. Otherwise skip. Nondeep Form gets
background. For the rest use gateOther on the four families of
[ReaderGateOff](../../src/ReaderGateOff2752.lean). No gate gives
background. On a quarter require both zeros available before testing
the prescribed pair and nonce. On a middle call filter out candidates
with any hidden source before comparing their operands, taking the
first remaining match. This is extensionally pick since conjunction
commutes. On a chain skip when unavailable, otherwise use the physical
test. On recorded and fixed upper cells use the recorded partial
answer. A skip uses the tape at h, never an earlier unused word.
This definition distinguishes falling outside the gates from a
missing reply inside a gate.

For packet classification use **images of constructors**. For
each legal stage take all in-range indices and all operands of the
parser's width, including spare fields accepted by the observer.
Accept q when the full query including block count equals an encoded
element. This is a finite existential. Recover the index by the
parser, checking re-encoding. Use deepAt, Form, Q.decode, M.decode
and U.cells directly on their observer domains. In particular do
not impose a genuine operand test or a quarter nonce restriction
to collect a live fee. Use the first applicable case below.

| Snapshot or packet | Row |
|---|---:|
| none | 11 |
| present done, sign or framed | 0 |
| padding query, including repeats | 6 |
| remaining repeats | 0 |
| seed Form | 6 |
| deep output (45,33), (45,34), remaining nonseed deep | 8,7,2 |
| quarter, middle | 2,1 |
| owner root or join, judge draw | 3,5 |
| chain start, chain interior | 10,9 |
| single tip or HT join excluding key merge | 4 |
| eligible nonterminal link | 11 |
| ordered eligible terminal with reserve | 12 for double, 13 for key |
| all others | 0 |

Use the full row fee throughout, as permitted by MachineReader §4.1
for the active cases, or zero only inactive input fees as there.
For the exact live-fee convention zero the inactive deep, quarter
and middle fees. Use the same convention in the source sum. Set
marks only at free output targets using the incidence guard of
ReaderService §4. In particular rate and mark selection never
affect replies. Row 11 at none leaves the policy memory unchanged.

## 3. Reserve proof

At HT1 and HT2 double tips link kind 1 to kind 9 at the same
tree, layer, leaf and nonce with zero high mask, the whole earlier
reply in words 2…5 and zero trailing words. At the key use
[merge → repeatQ 0 → repeatQ 1](../../src/Alias29PkQueries.lean),
again with the entire preceding reply. Require the exact headers.
The double families have different layers. The key merge has
layer 3 and height 8, and the repeat headers distinguish the two
remaining stages. Thus each eligible read has a unique stage.
An eligible read here means a first public read on a free cell
of the given stage. Track its chronological index, even when two
replies coincide.

At a terminal inspect the earlier first reads and require a chain
from stage one following the indicated successors. Choose the
lexicographically first witnessing tuple. Its r−1 indices are
distinct by stage. If it shared one with an earlier paid tuple,
that index and its full answer determine the next address. Its
first public read has a unique index. Induct along the remaining
stages to conclude the same terminal first read, a contradiction.
No injectivity of the hash is used.

Before each present step keep the set of earlier eligible
nonterminals minus the indices used by paid tuples. Its size is
at most the balance. Initially both are zero after the prefix.
Row 11 adds one credit, rows of cost one leave it unchanged and
a paid terminal removes exactly r−1 distinct available indices,
matching e+1−r. A missing snapshot can only add slack. Therefore
every ordered terminal has e≥r−1 before checking its guard, even
if the mark is false. Unordered terminals get row 0 and consume
nothing. This proves budget on the physical path. On arbitrary
snapshots enforce the explicit guard, proving the policy field
without a history invariant.

The construction uses the packet-domain disjointness and output
target bounds of [MachineReader §4.1](Uniform2754WorkerThreeMachineReader.md)
and the physical gate and record identifications. It supplies no
new image simulation. The reserve uses exactly the existing rows
and costs zero additional µG.
