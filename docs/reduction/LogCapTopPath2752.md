# The first HT3 return for capped termination

## Approach and estimate

Use the exact first-return path of the signer simulation, keeping
the zero status on a miss. Independently price a segment stopping
at the return PC. Truncate that price to the simulation endpoint.
This changes neither ledger. The target remains 609051 blocks and
4408522852 ordinary cycles through the first return. The prefix to
first seek is already bounded by 380723 and 89047476, leaving
228328 and 4319475376. The walk estimate of
[WalkReturn](SignLogHT3WalkReturn2752.md) fits this remainder.

## Path argument

Let a live path be a sequence of ordinary steps and hash steps at
the same fixed h with no source PC equal to 0x1010. Suppose that
a fixed segment from the same state has postcondition implying that
PC. Replace the postcondition by any predicate satisfied at the
live path endpoint. For a segment that is already closed retain
the closed proof. For next the live path has to be empty, since
any source would contradict the PC. For a block of ordinary steps
peel off one at a time. An empty live path lets us stop immediately
with both charges zero and weaken. Otherwise the fetched instruction
and its ordinary successor agree by determinism. An ECALL cannot be
an ordinary step. For a hash, the common state and h determine the
successor. Induct on the remaining segment. Weakening is transitive.
This also works if a longer priced segment goes past the return.

## Status argument

[Exit](../../src/SignLogHT3HeapOffer2752.lean) has a hit field
conditional on a successful ideal result. Strengthen it with the
zero flag on none. For some reuse Offer.finish. For none specialize
[Code.finish](../../src/TopReturn2752.lean) with the empty mapped
result. The flag is definitionally zero. The unchanged memory and
two saved registers give Kept just as in the old result. Retain
this conjunction through root_exit, the last bind of recovery,
and both branches of walk. No new execution debit is involved.

For each secret, message and hash use signer_seek, the strengthened
walk and top_path. Compose the two live paths. Split on the full
pass result. None yields a zero return, so choose arbitrary tree and
mark and discharge both nonzero implications by contradiction. For
some a the root evaluates to the mapped pair by unfolding scanFull.
Apply Exit.success, top_of_front and packed_of_top_back to the same
endpoint, using its BootSpan for the pads. Thus the endpoint has
PackedTopBack on either outcome. Apply the path argument with the
independent price. This reduces the remaining work to the scalar
priced return, without a status or selection premise.

## Proof cost

Induct on the abstract segment and the ordinary steps separately.
Keep the heap descent behind State.down. The only repeated work in
the source is the last bind at each choice, with the larger result
predicate. No traversal over concrete inputs or unrolling of the
walk budget is needed.

## A potential for the two passes

Use the event prices of [WalkReturn](SignLogHT3WalkReturn2752.md).
Group the two child nodes of each join into one bill. The schedule
gives both nodes size d equal to the child field at the parent.
At a node with i insertions and u uses, spend

    4 i (i − 1) + 8 d u + 1500 (i + u).

The marginal at insertion i is 8i + 1500, so a twin scan up to i
older entries fits. A use has up to d complete entries to inspect.
At i ≤ 2d and u ≤ d the node total is at most 24 d² + 4500 d.
The two children together use at most 4d blocks.

For the join itself use the lazy and combine ordinals from WalkReturn.
Charge 5 and 9 per unit of ordinal advance respectively and 1500
per draw or row opened. At most d² in each ordinal, 2d draws
and d rows give 14 d² + 4500 d. Thus sum 62 d² + 13500 d over
the 411 parents, plus 1500 per frame including the spare. This
groups accounting recipients independently of execution order.
The proof sums a generic function of d on ten constant ranges,
then instantiates it for both prices. The bounds on intermediate
counters are enough even when the root returns early.
