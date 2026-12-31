# Mixed first seeks for two paid records

For section 2.5.2 use the following theorem in the A5 namespace.
All capitalized states below are independent variables. In particular
the hashes and messages in x and X need not agree.

    (f : Front x d w y u s a b₀)
    (g : Front X D W Y U S A b)
    (place : X.p = x.p) (carry : Y = y) :
    OfferBase a b ∧ InitialPair (height x.p) a b ∧ Held a b a b

The carry here is exactly the natural number readTarget, not the
unknown full output of the upper stage. Any equality implying this
one suffices. For a family indexed by place, transport from X.p to
x.p by eliminating the equality on an abstract pair of places.
For example obtain SearchStart (height x.p) ((model X Y).setPC
0x69cc) b by rewriting the height argument of g.pair.second. This
does not rewrite the payment or its model entry.

## Three words of OfferBase

Apply Front.offers to f on the left and g on the right. Rewrite
the second OfferAt index with place. Transitivity of right.tag
with the inverse of left.tag gives equality of toNat at 4328.
Repeat with pos at 4320. In each case use BitVec.eq_of_toNat_eq
to recover a word equality oriented from b to a.

For the target use the *physical* first seek of each front. At
0x18f0 the address has toNat 6384. It lies in the closed interval
from 0x18d0 (6352) to 0x1920 (6432) and differs from the excluded
0x18f8 (6392). Thus f.pair.first.ready.saved
identifies the word at a with that at s. The corresponding
equality for g identifies A with S. Since readTarget is just
toNat at that address, g.target, carry and f.target.symm give
the equality of the projections at S and s, hence of the words.
Compose in order

    b[0x18f0] = A[0x18f0] = S[0x18f0] = s[0x18f0] = a[0x18f0].

The first equality is g.pair.offer.target. There is no requirement
that b start on the physical ring or carry the same digest as a.

## Paired inventory

Write h = height x.p. Use SearchStart.installed separately on
f.pair.first and the transported g.pair.second. Obtain Ready h l a
and Ready h r b, denoted L and R, and equations e and E identifying
each seek's word at 0x2008 with its own word at 4320. The witnesses
l and r need no relation. With P the OfferBase just proved, let
K = E.trans (P.pos.trans e.symm). This is the packet field.

Apply LogRows.paired L R for the zero inventory. For 1 ≤ j < 2·h.count,
(alike L R lo hi).limit gives the heads' pointer equality, and its
zero and other fields give both cursors at framePtr j + 24. For
1 ≤ j < h.count compose the innerAt modulus equations of R and L
in that order, reversing the second, and apply congrArg
(BitVec.zeroExtend 64). This is the word at offset 12. For j equal
to 2 or 3 and i < 64 take heads_zero L i hi j hj and heads_zero R
i hi j hj independently. Finally at 0x100008 use

    R.position.trans (R.posCopy.symm.trans
      (K.trans (L.posCopy.trans L.position.symm))).

This proves every InitialPair field without invoking ComparedSearch
on the mixed pair. That stronger premise would have silently shared
the digest.

## Initial Held

Both OwnerInputs, both highFrame fields and both position fields
are reflexive. Use f.tables.1 and g.tables.2. The equalities for
number and pads are respectively

    g.fresh.2.1.trans f.fresh.1.1.symm
    g.fresh.2.2.trans f.fresh.1.2.symm.

For the strict bound reuse f.held.small since its type mentions only
a. These are all eleven fields of Held. In particular this argument
requires no equality of high memory between machines. Such equality
belongs to MenuData and still has to be supplied there.

## From the mixed pair to the root boundary

In addition take rows : OrdinaryRows x a, labels : SameLabels
(height x.p).value.toNat a b, and high : Stores.Menu.High a b.
Then

    Seeking x (beginAt a) (fun _ => 0)
      (∅ : Finset (Slot (height x.p))) a b 1

holds. Here are the substitutions in the proof of startSeek and
startBoth of SignLogA5Base2752. Write I and H for the mixed
InitialPair and Held above. Use left start F = f.pair.first,
right start G = g.pair.second at the rewritten height, and L,R
for f.vacant.1 and g.vacant.2 with the same rewrite on R.

1. For Descriptors use firstFixed F f.headers.1 f.offers.1 on the
   left. On the right apply firstFixed to G with g.headers.2 and
   g.offers.2 transported to the common height and place. Use
   congrArg BitVec.toNat on I.limits at every index, rootAt F for
   modulus 128 and I.divisors for comparison. For MenuData take
   labels, high and G.ready.parameters.digits. The last field may
   equivalently be transported by keep along H.right at 5120.
2. Origins.empty f rows uses only the original left front and its
   rows. Pair empty I.frames (Cache.empty F.ready.clear G.ready.clear)
   with valuesEmpty at the zero counts. Use the preceding descriptors
   and menu, initialDirectory I at beginAt a and L.heads.
3. The two active facts are L.root.ready.active and R.root.ready.active.
   Use L.spacing, R.spacing and startControl (x := x) on each
   search start, including G. Its input only names the height, not
   the message. For twin use G.ready.seek.twin followed by the
   inverse of F.ready.seek.twin. The final small count follows by
   rewriting f.fresh.1.1 and deciding the resulting numeral comparison.
   This completes Both.
4. The root index has lower bound by reflexivity and upper bound
   by width at the common height. Take L.root.pc, R.root.pc,
   L.root.ptr, R.root.ptr, the root constructor and initialResting
   L R (beginAt a). This gives the stated Seeking.

Thus if p : Progress x (height x.p) a b, apply p.run to H and
the seek boundary just constructed. For the resulting Within use
Reserve.initialRank F L (beginAt a). Rewrite the credit/slot terms
with f.fresh.1.amount.1, f.fresh.1.amount.2.2 and
g.fresh.2.amount.2.2 respectively. The remaining arithmetic is
identical to initialBudget since rank uses only F and L. In
particular the two numeric bounds 666311421 and CYCLE_LIMIT -
33688580 are in increasing order as soon as CYCLE_LIMIT ≥ 700000001,
which is the closed inequality checked in initialBudget. Weakening
gives pairBudgetFor (SuccessAt x a b) x.h x.p a b with those
bounds. Both sides still use x.h. Replaying the right trace with
X.h requires the separate permitted-query argument of 2.5.5.3.
