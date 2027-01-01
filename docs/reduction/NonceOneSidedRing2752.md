# One-sided upper search and ring transfer (R.13.4.3)

A success at x and the entry of a second search at y suffice to
compare the layer results. This matters for ReachedReplay because
a failing y has no returned receipt to compare with x.

## Entry data before success

For any Payment.Entry y e z l n v a the low seed at a is seed128 y.sk.
Use entry.req.extra at addresses 16 and 24 followed by y.scan.carry.seed
and the two initial key words. Concatenating the two extractions gives
the required seed. Entry.physicalTree gives the x11 coordinate.
Neither assertion mentions the result of the search.

In Search.commonInputs keep the successful left Search x d w l m u s t
and its one flag. Replace the right Search and its one flag by just
Entry y e z l n v a. With the same launches, place equality, CoeffAt
and Scheduled facts, the conclusion remains

    ∃ I, PreparedBuild x l m s I ∧ PreparedBuild y l n a I.

Indeed the left return gives the tree bound. Entry data give the right
seed and coordinate. Use Entry.commonBuild twice and builderAcross,
then SameDomain.shared and SameDomain.model on the right.

## Result equality

Specialize m and n to the respective layer inputs. Add the same
SearchPublic agreement, top-target equality and input equality as
Search.commonWon. Then

    Search.resultAcrossEntry : (result x l).2 = (result y l).2.

Run togetherPublic from the left seek. A missing heap contradicts
the left hit using base.run, base_zero and the left Search.tag. For
a returned heap, run the two left model builds and replay the two
right model builds under the public-request agreement. Both base
models give base selections. The two chosen models share their heap
and yield the same selected cells. Apply selectedAcross to these four
model selections. The comparison of the two *actual* final machine
states in Search.commonWon was only needed for its other conclusion.
No identification of a right actual hit is used here.

## Propagating to the ring

Let ex : EligiblePaid raw h x and let y have the same place. Suppose
y has a launch with an arrival from y.t and the four remaining
EligiblePaid fields (leaves, coefficient, schedule, direct reads).
Then y has a ring cut and hence EligiblePaid raw h y.

Use passRead and topFields on the two launches to compare their top
targets. For any right search use the corresponding successful left
search from ringSearches and resultAcrossEntry. To compare at ht2
use reflexive input equality. At ht1 its Chain.mid predecessor gives
the ht2 search, so projecting the second component of that comparison
gives ht1 input equality. At ht0 its Chain.low and Chain.mid
predecessors supply the first two searches. Project twice in order.
Thus every actually reached right search has the same result pair as
the successful left search, even if it was assumed to fail.

Apply Payment.chain to the right launch. In its Zero branch the
comparison makes the first result flag true by the left tag. The
right tag forces register x10 to equal one, contradicting zero.
The remaining branch supplies the right RingCut. EligiblePaid.carry
then gives equality of owner inputs. For a banked y the required
launch and arrival come from physicalLaunchGoal.

This removes the three upper failure cases. Owner success and the
four eligibility data for a transformed first trial still require
separate proofs. The statement allows different keys and messages.
