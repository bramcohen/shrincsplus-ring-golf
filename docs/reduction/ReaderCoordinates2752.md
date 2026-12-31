# Free upper cells and editable quarter replies at 2,752

## Approach

Two small set calculations finish the bookkeeping in
`ReaderRegistration2752.md` and
`ReaderRisk2752.md`. In registration the old intersection
must be unchanged. In the risk calculation the two omitted replies
chosen for a half comparison must remain editable even after
conditioning on the opposite quarter.

## Estimate

The registration extends the upper set by exactly the missing linked
queries. The added cells contribute zero to the intersection with
the recorded set. There are 300 increasing pairs in the longest
half menu. Across both half sites the three profiles require
2(300 + 136 + 105) = 1082 checks before multiplication by owner
counts. Each uses two distinct cells on one side. The two opposite
cells can coincide with one another. No adjustment to the
119808 comparison count or to the probability bound is needed.

[The coordinate check](scripts/reader_coordinates_2752.py) tests all eight
membership cases and the 1,082 pairs. It selects the left side 892 times
and the right side 190 times. The two opposite cells coincide in 388 cases.

## Registration

Write L for the packet predicate, R for the recorded set and U for
the old upper set. The pool selects the one-block words satisfying
its predicate. Let

    U' = U ∪ pool (fun q => L q ∧ q ∉ R).

Each old upper member remains in U'. If q is recorded, the second
summand cannot contain q by its defining predicate. Hence
U' ∩ R = U ∩ R and disjointness is preserved in both directions.
If q belongs to U' but not U, membership in the pool gives L q and
q ∉ R. Conversely a linked q absent from both old sets enters the
pool by its one-block shape. This argument does not depend on the
order in which a reader considers the families.

## Choosing cells

For a single owner and half site let c map a side and a nonce
index below five to a raw coordinate. Assume that c is injective
on these ten coordinates. The square-prefix map of
[LowerInputs §3.1](Uniform2754WorkerThreeLowerInputs.md#31-the-exact-pairs)
gives coordinates P(i,b). Use false for left and true for right.
For i < j < 25 choose b to be right precisely when
P(i,left) = P(j,left). The inverse identity in ReaderRisk rules out
equality on both sides, so P(i,b) ≠ P(j,b). Both selected coordinates
exist in the relevant menu by the bounds on the two children. The
unused part of the five-cell array does not enter the argument.

Write a sample as z = (x,t), with t indexed by raw coordinates.
For a projection π omitting all ten coordinates, take S to be the
class π(z) = e. The omission hypothesis means that replacing t by
a table agreeing off these coordinates does not change π. With
the projected functions fixed, let H(b) send a nonce label to its
quarter zero. For each half index u write

    Y(u,d) = H(d)(label(t(c(d,P(u,d))))).

Fix the ordered pair of opposite values (Y(i,!b),Y(j,!b)) = (v,w).
Changing the two selected replies preserves π. Each opposite
coordinate is distinct from both selected ones by its side, even
if v = w or the opposite indices are equal. Therefore the refined
class remains closed under replacement of the two chosen replies.
The same proof works for an empty class.

## From pairs to the next argument

Let J send a pair of quarter zeros to the argument of the function
F being tested. At the first half comparison J is the identity.
For a later comparison J includes the already fixed half step and
the preceding unary steps. Define

    line(false,v,y) = (y,v),    line(true,v,y) = (v,y).
    L(a) = J(line(b,v,H(b)(a))),    R(a) = J(line(b,w,H(b)(a))).

On the refined class the two actual arguments are L and R applied
to the two selected labels. This follows by splitting on the side
and substituting the fixed opposite values. The inputs are allowed
to take the same value. By the two-coordinate restoration and
separate-image identities of ReaderRisk, their joint histogram is
the product of the two image masses times the class size. The
weighted bound D for distinct arguments is the sole probabilistic
input for this step. The resulting comparison event is exactly
distinct inputs and equal outputs. For quarter sites, two different
indices on the same side already suffice with no opposite-side
conditioning.

## Proof cost

Use membership implications for the pool and Finset.disjoint_left.
Do not enumerate the one-block words. Reuse the inverse theorem and
the width-16 coordinate bounds for indices below 25. Use injectivity
and Boolean cases to prove the four exclusions. Prove closure under
edits separately from the two line identities. Finish by applying
Stable.comparison without expanding the histogram or the function
tables. The only case split in the line identity is on a Boolean.
