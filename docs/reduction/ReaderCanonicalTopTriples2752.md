# The canonical HT3 triples and the first upper carry

This is the HT3 part of PR #681. Fix a reference hash x and tree
n at layer L. For walkL 0 L n k i co, the evaluated list has length
k. If i % 12 ≠ 0 implies co = refCo x L n i, then for any j < k
its entry j is

    evalWithAnswerFn x (leafL L n (i+j) (refCo x L n (i+j))).

The length follows by induction on k and the outer cons equation,
with no premise on the incoming coefficients. For the entry claim
induct on k generalizing i, j and co. The initial refresh evaluates
to refCo at i, by its query branch or the incoming premise. The
zero index takes that head. At successor j, pass the just-refreshed
coefficients to the next start. If (i+1) % 12 ≠ 0, the quotient by 12
has not changed. Rewrite i+(j+1) as (i+1)+j for the induction result.

Use x = mixed r H, L=3, n=0 and i=0. The initial premise is
vacuous and the list has length 412. Suppose the physical top-leaf
evaluation is the same list, as in TopReplay.trueLeaf, and assume
the endpoint word equality of canonicalLeafEndpoint at every
i : Fin 412 and j : Fin 3. Then

    inputLeaves h sk = scanInput (tau hb 3 0 Y).

Both lists have length 412. At a valid list index i, the left side
is Top.triple of the reference leaf, by the walk entry formula.
The endpoint list in Top.triple maps getLastD with default 0.
The getD of this map at columns 19, 20 and 21 equals getLastD
of getD with default [] in the original leaf, since getLastD of []
is 0. Compare the natural values of the three BitVec 129 fields
by canonicalLeafEndpoint with j = 0, 1 and 2. The right-hand ofNat
keeps the value because the tau word is below 131 · 2^121 < 2^129.

In particular, given Launch A d w and this reference evaluation
for A.h and A.sk, assume Y agrees with A.h on the HT3 block
J_HT3. Apply paidBase_covers with the triple equality and that
block agreement. This yields rec3 hb (paidBase hb input) Y =
some o and the launch target at 0x18f0 equals
(o A.p.2.2.2).val % 55304. This is the starting carry for #682.

Obtaining the reference evaluation and block agreement from
the actual paid RingBackground remains the caller's obligation.
