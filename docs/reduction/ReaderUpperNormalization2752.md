# Upper chain normalization in the installed posterior

astra-w21, R.13.2.2 at Bundle E 1aac672a7d. The existing
InstalledPosterior.rowDecisions gives the paid decisions the
quarter-shifted ordinary table. It does not normalize the upper chain
words. ReaderEndpoints.tau reads the zero-operand endpoints of its
input. NonceUndo.feedAt reads the packets selected by the upper walk on
the actual table. These coordinate systems need an explicit equation.

## An equivalence on the finite ordinary table

Fix the raw table and a domain containing Bank.book. Write H for the
ordinary table extended outside its domain. Define N on Tables D by

    N(h)(q) = H(UpperWalk.unmove raw H q.val).

The snapshot UpperWalk.undo raw H D has retained table some (N(h)(q)).
For an arbitrary z : Tables D let snapshot(z) have the same raw table,
unit coin, and retained table some (z(q)). Define A(z) on D to use
snapshot(z).placed at a classified chain query, and z(q) at every
unclassified query. Then A(N(h)) = h. In the classified case the
snapshot reduces to UpperWalk.undo and undoPlaced gives H(q.val).
In the unclassified case unmove fixes q, so the result is again h(q).
Since Tables D is finite, a left inverse gives bijectivity of N.
Consequently N is an equivalence and A is its inverse.

At a classified distinguished query (allSched 0).d0 k, with k in
range, N gives the physical feedAt value. The query belongs to D
by the Bank membership theorem for classified queries. Here
distinguishedAt applies to the snapshot reference, and referenceAt
identifies that reference with the value of N at this coordinate.
This is the available endpoint transport. To apply it to tau, identify
the relevant q_end with the distinguished query in its class. If an
endpoint uses another representative of that same class, a fixed
classwise swap after N can put the distinguished value at q_end. In
that version the source must identify each required endpoint's class
and prove it specifies a unique endpoint in that class.

## Message splicing commutes with this equivalence

A message query has cls = none by classify_msg and clsK. Hence changing
only message coordinates leaves mix (rawRef raw) H unchanged as a
function. At a classified query the message splice leaves its value
unchanged, and outside D both extensions use the same default. At an
unclassified query mix already uses rawRef. Thus the schedule in
unmove is identical before and after splicing.

On a message query unmove is the identity. On a classified query
unmove maps within its class by sameMove and movedClass, so it cannot
enter the message set. On the remaining queries unmove is again the
identity. Pointwise this proves

    N(spliceMsg h dummy) = spliceMsg (N h) dummy.

The last equality also holds for A, by applying the injective N and
using both inverse identities. In particular N and A preserve the
ordinary message words. The same argument applies to a fixed
classwise change of distinguished representatives, if needed above.

## Apply the equivalence to the posterior count

For each seed s use the fixed-table permutation
π_s = N ∘ shift_s. The other order is available if dictated by the
installed comparison. The count and the inverse projection use the
chosen order consistently. With the displayed order, make the tag
target t = spliceMsg (π_s h) dummy and evaluate paid decisions on t.
Evaluate the physical carry at A(t), which equals
spliceMsg (shift_s h) dummy by the splice equation. By carry_splice
and carry_shift this has the original cleaned top carry. Separately,
the message observations still read the original h. Thus the decoder
and live weight in the fixed-seed sum are the decoder and weight of
the target tag on the successful splicing fiber.

The proof of seed_mass now reindexes ordinary tables by π_s.
The product weights, restricted salt sum and decoded-ticket count
are exactly the existing ones. The refined tag retains the uniform
seed factor. The separate per-base freshness equality fixes the
raw and coin tickets first, then applies the same permutation
count at that fixed raw value. It uses the existing flat seed
marginal and the existing forward ticket marginal.

The physical tag record uses A(t) as its table, with the same raw,
coin and posterior fiber. Inverting π_s on t recovers
spliceMsg h dummy because each component commutes with splicing.
This requires no commutation between N and shift_s. The full
semantics still require the endpoint comparison above and the
matching paid owner and acceptance fields at the installed winner.
The existing build jobs check the earlier formal interfaces and
cannot discharge those semantic equalities by themselves.

## The fixed canonical-endpoint permutation

This is the endpoint adapter of g6r7's ReaderChainTable2752 paper
at ba2710f5b6b154c33a2bb4ab019b53755a0e4678 (#680). Use endpoints
indexed by a layer in Fin 4, a tree in Fin (treesL l), a leaf in
Fin (leaves l), and j in Fin 3. The class of its q_end is
idxL l n i (18 + l % 2 + j) (stop l). In classify_chain the tree,
leaf and column bounds remove the three modular reductions.
The class predicate then holds by the layer, tree and leaf bounds,
by the three column choices, and by stop l + 1 < widthL l c.

In each layer its class has the form

    start l + n * perTree l + i * perLeaf l + a_l + b_l * j.

The constants for the last three terms are as follows.

| Layer | perLeaf | a_l | b_l |
| --- | ---: | ---: | ---: |
| 0 | 1113 | 1006 | 53 |
| 1 | 924 | 839 | 42 |
| 2 | 1113 | 1006 | 53 |
| 3 | 923 | 838 | 42 |

For layer 3 the offset of any one of these columns includes the
shorter column zero. In every row the last residual, at j = 2,
is perLeaf l - 1. Thus these classes lie in the appropriate
successive leaf, tree and layer intervals, and all are below total.
Equality recovers the layer, tree and leaf by those intervals,
then j by the positive factor b_l.

For a query of one of the endpoint classes, swap the corresponding
endpoint with the distinguished query of that class. Otherwise leave
the query alone. The endpoints of each swap share a class, and both
are in D. The class is therefore preserved under this coordinate
map and the second application uses the identical swap. This is an
involution. At an endpoint it returns the distinguished query, so
precomposing the table N(h) with this map gives the required feedAt
value at q_end. The map fixes message queries and cannot send an
unframed coordinate into the message set, so this additional
coordinate permutation also commutes with message splicing.

## Use the same physical feed after the quarter shift

A query with an upper-walk class has low byte 0 or 4 by
Physical.parsedK and class_cell. A quarter query has low
byte 231. Thus phiShift fixes classified queries by
phiShift_off_quarter. In mix, the other queries take the
raw reference. The mixed hash, and hence tp of each chain
class, is identical before and after phiShift. The selected
tp at an in-range class is itself classified by htp, and
phiShift fixes its ordinary reply too. Therefore feedAt
is identical under the two input tables. Applying the
canonical endpoint theorem to the shifted table gives the
original physical feedAt value at every canonical endpoint.

The code interface keeps a raw-dependent word permutation
normalizedShift and its inverse placement physicalTarget.
normalizedCarry evaluates carryOfTop at the inverse
placement of a tag target. At a shifted normalized row
this cancels the chain normalization, then carry_shift
identifies the same ordinary carry. At a spliced target,
the inverse splice equation and carry_splice preserve that
carry. Keep rowDecoder directly on the ordinary table and
use this equality when reindexing by normalizedShift.
The old raw-independent count lemmas specialize the
new raw-dependent versions with a constant raw argument.

## Projected triples at the paid tree indices

For l : Fin 4 and n : Fin (treesL l), form physicalTau by applying
project to feedAt at each endpoint class of (l,n,i,j).
Function extensionality in i and j and normalizedShift_endpoint
give tau of the normalized shifted table equal to physicalTau.

The actual paid row steps use indices in these ranges. HT3 uses
n = 0. The top step uses d < 412. For the suffix step,
s.1 + 512*s.2 < 512*412 from the two component bounds.
For the branch step,
b.1 + 1024*(b.2.1 + 512*b.2.2) < 1024*512*412:
the first component is below 992, hence below 1024, and the
inner pair obeys the suffix bound. These are the respective
values of treesL for layers 3, 2, 1 and 0. The generic
Replacement.endpoints congruence has a different purpose and
can stay stated for every n. The physical comparison here
only uses the scheduled indices.

## The projected word is the stored chain node

The final endpoint steps are 41 and 52, where the physical
chain uses chainNodeOf. For a reply a, the low 121 bits of a
are the low term in project a. Extracting 64 bits from bit
128 gives a.toNat / 2^128 % 2^64. Reducing that at modulus
131 and shifting left by 121 gives the high term. The sum
is below 131 * 2^121, hence below 2^129, so making the
129-bit node does not truncate it. This proves
(project a).val = (chainNodeOf a).toNat.

Combining this identity with normalizedShift_tau turns each
paid triple entry into the natural value of the physical
chain node at that endpoint. Existing chainNodeOf_parts
then describes its low, middle and high machine words.
An application to stored triples still needs the execution
record identifying which physical chain words were stored.

## Transfer an observed scheduled reply

Fix a physical query q on the upper walk of the ordinary
member hash, with the class of endpoint (l,n,i,j).
UpperWalk.fedMixed identifies the mixed answer at q with
feedAt at that class. Since q is classified, the mixed
answer is the ordinary hash at q. TopReplay.scheduled
from Uniform2752NonceBuilderSchedule gives equality of
the actual reader hash and the ordinary member hash at
this same query when the installed gate keeps its reads.

Combine these two word equalities with
normalizedShift_tau_node. The projected paid triple entry
equals the numeric chain node of the actual reader reply
at q. This is a direct local transfer, with premises on the
same scheduled query. The stored-state proof supplies
the membership and class for the execution's endpoint
query and the three matching memory limbs.

## HT3 block values after normalization

The first-carry calculation in ReaderCanonicalTopTriples2752
compares the normalized table with the machine hash on the
HT3 traversal block. For a bank coordinate q in J_HT3, its
packet class is one of htLeafFirst, htLeafAgain or htMerkle,
all at layer 3 and tree 0. The chain catalogue clsK is none
on each of these kinds. Both the upper undo and the endpoint
swap therefore fix q.

These kinds satisfy Physical.treeKind. By Physical.class_cell
the low byte of the packet is 0 or 4. The low byte of a
quarter query is 231. Thus the quarter permutation also fixes
q. In particular normalizedShift at q equals the ordinary
table at q, which equals its extension at q by bank membership.

In the HT3 first-carry application the endpoint equality in
ReaderCanonicalTopTriples2752 is exactly normalizedShift_endpoint
at (3,0,i,j). The degree column 18 + 3 % 2 + j is 19 + j.
Separately, agreement between the ordinary and machine hashes
at an HT3 coordinate transfers to the normalized table by
the preceding block identity. The machine agreement needs
to hold only for coordinates called by the selected fullPass,
as in paidBase_covers. A property of the ordinary hash on those
calls and the top-leaf evaluation are still required.

## Agreement along the physical first-carry scan

Write H for the ordinary table extended from D, A for the
physical hash, and P for TopReplay.scan r H. Suppose H and A
agree on queries of P under H. In an installed gate this is the
conclusion of TopReplay.scanRead on retained fixed scan queries,
with the ordinary and physical hash arguments in that order
in the conclusion. By queryList_and_eval_eq, evaluating P with
A gives the same ordered query list as evaluating P with H.

Once the canonical HT3 triples identify P with fullPass of the
normalized scanInput, a J_HT3 coordinate on the physical
fullPass is consequently on the ordinary scan. The two hash
values at it agree. The HT3 block identity identifies the
normalized table entry at that coordinate with the ordinary
entry, which is the same as its extension since the coordinate
is in D. This is precisely the called-coordinate word equality
of paidBase_covers. The proof neither needs nor infers equality
at HT3 coordinates that the fullPass does not visit.

## The direct background supplies the upper cylinder blocks

RingBackground already includes physical agreement with the
ordinary hash at every DirectGate.Direct query. This is enough
for the entire HT3 block and for every paid upper row block.

For J_HT3 the packet kind is a tree kind, so Physical.class_cell
gives a single-block query and low byte 0 or 4. The chain class
is none. These are exactly the three Direct fields.

For a query in a paid upper row, its address has positive rank:
the layer index is 1, 2 or 3. First, a classified chain is in
MaskClasses.G2752. The disjointness hG would give no row address,
so the query's chain class is none. To obtain the Direct header,
expand kindRow. If htOfKind supplies the row, the classifier
must have one of the three tree kinds, so class_cell again gives
the single-block and low-byte fields. If offerAddr2752 supplies
the row, offerOf is some. Its two initial tests force the query
to be single-block, and offerWords forces the first word's low
byte to be 4. Physical.word_zero and 256 dividing 2^64 transfer
that low byte to the query. In the final fallback, posAddr can
only produce a leaf address, which has rank zero. This is
incompatible with a paid upper row.

Every Direct query has no chain class and its low byte differs
from 231, so both normalization permutations fix it. At a
Direct coordinate of D, normalizedShift therefore gives the
ordinary extended hash. If the paid witness has RingBackground
against this hash, its Direct component turns that identity
into the exact physical word. This supplies fullBlock for each
paid lower cylinder and the complete block premise of
canonicalFirstCarry for HT3. In this application no extra
retained-scan premise is needed for block agreement.
