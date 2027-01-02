# R.12 — from canonical endpoint words to the physical triples

Paper continuation of #680. Definitions and numerical constants
measured by inspection of f490388a8905af3ce8f8badea8637b0502dc5871.
All bounds and identities below are exact. Use its ordinary hash h,
raw r, x = mixed r h and canonical table Y. Assume Bank.book ⊆ D.
Use a reached receipt with actual paid input A, its At identification,
the undo packet equality and DirectGate.Fixed. The actual hash A.h
need not equal h everywhere.

## One endpoint calculation for all four layers

Fix L < 4, n < treesL L, f < htN L and j < 3. Identify f with
the corresponding finite leaf index by cases on L. Write

    c = 18 + L % 2 + j
    T = tau hb L n Y
    m = evalWithAnswerFn x (leafL L n f (refCo x L n f)).

Then ((m.getD c []).getLastD 0).toNat = (T f j).val.

Indeed leafListed supplies Listed x on this very leaf. Unroll
chainsLs up to column c. More precisely for remaining count a,
first column d and d ≤ c < d+a, induct on a generalizing d and
the endpoint accumulator. At a successor take Listed.parts for
the head chain and again on the continuation to isolate the tail.
The result is a cons. If d < c, reduce getD at c-d to getD at
c-(d+1) on the tail and use induction with the actual appended
endpoint. Otherwise take the head chain. The initial bound follows
from chainsL = plainL + 9 and c = plainL + 6 + j.

On chainL with positive remaining count b keep the invariant
st+b = widthL L c - 1. Induct on b, generalizing st and the current
node. Each successor gives the listed hQuery by parts, and the
listed recursive call on chainNodeOf of its reply by parts on the
evaluated continuation. Every chain result is nonempty by the two
equations for chainL. Thus getLastD of the cons is getLastD of
the recursive result. When b = 1 this result is a singleton, and
st = stop L by the width formulas (the odd top exception has c = 0
and cannot occur here). By cls_step the query has class
idxL L n f c (stop L). Membership from Listed lets fedMixed
identify its actual answer with feedAt, hence with Y at endpoint
by #680. In particular this step needs no equality between a
zero-operand packet and the packet at the current node.

For answer z, chainNodeOf z has natural value

    z.toNat % 2^121 + (z.toNat / 2^128 % 2^64 % 131) * 2^121

by toNat_extractLsb' and HI_A. The sum is below 131 · 2^121
and hence below 2^129. The outer ofNat loses nothing, and commuting
the product gives exactly project. This proves the assertion.

## HT3

Take the left side of Receipt.At.commonTop in NonceSelectedTop:
rewrite by At.hash and At.sk and use trueLeaf with the coefficient,
attachment and keeps witnesses from Reached.fit and the packet
equality. The resulting leaves are evalWithAnswerFn x on
layerLeaves 0 3 0. Their length is 412 and entry f is the m above.
For the latter two statements use induction on the remaining count
of walkL with starting index i and the premise

    i % 12 ≠ 0 → co = refCo x 3 0 i.

As in Listed.walk, refreshL evaluates to refCo at i by either
branch. The head is the claimed leaf. The tail starts at i+1 with
the refreshed coefficients, valid because (i+1)/12 = i/12 whenever
(i+1)%12 ≠ 0. The initial premise at zero is vacuous.

Map Top.triple over this list. The three getD indices of endpoints
are 19,20,21. Mapping getLastD and taking getD with default zero
gives the same result as taking getD with default [] then getLastD,
including at a missing index. The endpoint calculation and BitVec
extensionality therefore give, by list extensionality,

    inputLeaves A.h A.sk = scanInput (tau hb 3 0 Y).

## Lower builders

Let l be any of ht2, ht1, ht0, L = (layerNumber l).val. Given
Builder A.h l o v qs, seedWords o = seed128 A.sk and
n = (o.getReg .x11).toNat < treesL L, we have

    TaggedLeaf A.h l o (tau hb L n Y).

Use CoeffAt A.sk r A.h and Scheduled r h A.h from At.setupBuilder.
Follow the left half of builderAcross in NonceBuilderAcross. For
each f take sourceResult, rewrite the seed in its ResultLeaf and
apply leafFacts. Its reference is precisely m above by unfolding
block at zero, builderPlain and cases on l. For each j take the
EndRead field for column plain l + 6 + j. For each a = 0,1,2 put
k = 3*j+a < 9. Rewrite v.getMem (source f k) by sourceResult's
word equality and Dispatched.output.words. Use the **specific**
offset 8*a in LowerLeaf.source_off's proof, not an arbitrary member
of its existential conclusion. This address identity follows by
the same finite cases on l,j,a. Here k/3 = j and k%3 = a.

Consequently the low, middle and high fields of EndRead give,
for X the endpoint node, natural limb values

    X.toNat % 2^64,   X.toNat / 2^64 % 2^64,   X.toNat / 2^128.

For the last equality PairWrite.high tests bit 128 and X has
width 129, so the quotient is exactly zero or one and HT3.word
preserves it. Two applications of division with remainder now
give threeWords = X.toNat. This proves storesTri by the first
section. Finally Builder.cut supplies the lead and Leaf.Built
with this very v. No uniqueness argument for a second builder or
converse to Entry.tagged_builder is required.

## Hash agreement for the cylinders

Every query in J_HT3 or a PaidCell for one of the three lower
layers is Direct. For the latter unfold row2752 and kindRow.
Only htOfKind, or offerAddr2752 with offerOf_class, can give
the required address since posAddr can give only a leaf. The
possible kinds are htLeafFirst, htLeafAgain, htMerkle and offer.
For J_HT3 use topPacket directly. By classifyQuery all require
q.1 = 0, and by classifyWords the low byte is respectively zero
for tree packets or four for offers (rewrite by Physical.word_zero).
All have cls = none. Thus At.directReads identifies A.h with h
there, and both transformations of #680 fix these coordinates.
This proves fullBlock on the lower restrictions of Y and even
unconditional agreement on J_HT3.

With Launch, top_covers now gives a successful selection and
the actual target (w.getMem 0x18f0).toNat equal to the selected
label at A.p.2.2.2 reduced modulo 55304. For paid_covers the
tag and block premises are discharged given the indicated builder
inputs. The remaining work includes threading Entry, the tree
indices and targets through the successful path, handling earlier
failed picks, and the Lean integration. This is no assertion of
a complete sign test.
