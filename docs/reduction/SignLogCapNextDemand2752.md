# One more demand at a lazy join

## Approach

Use the successful physical lists supplied by the descendant theorem
in SignLogCapDescendant2752. At an internal join, one parent request
must select exactly one partner. Successive requests can select two
partners of the same child without asking either child for a new item.
Track the number of outputs already delivered, not just the number
of completed half-steps.

Fix the child lists x and y and their agreement relation. Write N(s)
for newp at half-step s, D(t) for disc through the first t half-steps
and L(t) for its length. Write S for stopStep. Let T(m) be emitHalfStep,
the first t ≤ S with L(t) ≥ m when m ≤ L(S). A request after m outputs
is permitted only when m < min(cap,L(S)). The capacity condition is
needed even if D(S) has more matches.

## Estimate

One successful request consumes either zero child draws or T(m+1)−T(m)
new draws. Over M requests this telescopes to T(M), at most S. No
uniform bound of one child draw per output is valid. Empty partner
lists can make the gap arbitrarily long. On an all-equal tag fixture
with two entries per side the block lengths are 0, 1, 1, 2. The last
two outputs therefore use the same half-step. The script checks both
branches and the initial empty prefix on small lists.

## Proof

Let t=T(m), u=T(m+1). Since L(u) ≥ m+1, u<t would contradict
disc_lt_of_lt_emitHalfStep at u for demand m. Thus t≤u. Also u>0
because D(0) is empty.

* If m<L(t), then L(t)≥m+1. Minimality for m+1 gives u≤t,
  hence u=t. In particular t>0. Minimality for m gives L(t−1)<m.
  The next partner is at zero-based offset m−L(t−1) of N(t−1).
  This offset is positive, and is strictly less than the block length
  by L(t)=L(t−1)+|N(t−1)|. The active child and peer lists are unchanged.
* Otherwise L(t)=m. As L(u)≥m+1, t<u. For t≤r<u one has
  m=L(t)≤L(r)<m+1. The first inequality follows by appending blocks,
  the second by minimality. Thus D(r)=D(t) because a prefix of equal
  length is the whole list. Every block from t through u−2 is empty,
  and N(u−1) is nonempty. The next partner is its first element.
  This includes m=0. It also covers t>0 when the previous request
  consumed the last partner and the scanner has yet to observe the
  terminal zero. In that case the empty suffix must be checked once
  before proceeding to draw t.

In both cases set q=u−1 and a=m−L(q). Then L(q)≤m<L(q+1).
The append identity D(q+1)=D(q)++N(q) and prefix inclusion into
D(S) show that D(S)[m]=N(q)[a]. Truncating to cap leaves this index
unchanged. Mapping the join's output function over the truncated list
therefore gives the exact next label. The half-step theorem for newp
identifies the fresh operand and earlier eligible partners in their
physical order. A successful evalPhys result supplies distinctness of
the mapped labels, hence the label is absent from the preceding
output prefix.

After the draw, the two child prefix lengths are ⌊(u+1)/2⌋ and
⌊u/2⌋. Their increases are nonnegative and sum to u−t. A unary node
instead requests precisely the next item of its single child by
unaryStep_descendant. Nothing in this argument assumes that a
descendant's control word is unchanged during its own scan.

## Lean cost and scope

Use the already proved minimality and reach inequalities, and prove
prefix inclusion by induction on the difference of the half-step
indices. Split the proof into monotonicity, the equal-step case,
the empty interval, and the index lookup. Keep all list lengths and
the cap symbolic. No search for the concrete first match and no
expansion of emitStepUpTo belongs in the kernel. The result specifies
the logical demands. Realizing one demand still needs a matching
physical cursor and an execution proof for each node kind.
