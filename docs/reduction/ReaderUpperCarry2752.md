# R.12 — threading the paid targets through the upper rows

Paper, using #680 and #681. Definitions, layer indices and constants
measured by reading f490388a8905af3ce8f8badea8637b0502dc5871.
All identities are exact. Keep D,hb,r,h,Y as there. Set C to
paidBase hb input. The argument takes **any** paid A with

    RingBackground r h A,   Launch A d w.

No winning receipt is needed here. Indeed RingBackground supplies
exactly the leaves equality, CoeffAt, Scheduled and Direct agreement
used in #681. This also applies to a FirstTrial by Reached.firstBackground
given its fixed and packet premises.

## Statement

Write p = A.p = (a,b,c,d₃), s = (c,d₃), B = (b,s). For a
Payment.RingCut A d w u all three upper W predicates at d₃,s,B
on Y are false, rec0 hb C B Y is some, and

    ((Uo₀ hb C).t p Y).2.val = (Payment.result A .ht0).2.2.

For Payment.Zero A d w l t the corresponding W is true and all
preceding upper W predicates are false. This distinction matters
because only a completed zero, not a missing success, witnesses W.

## Entry data for a search

For Search A d w l (Payment.input A l) u o t use its entry e.
Take buildOne A.h e.req.pc e.req.base e.req.link. Its Builder
has the inputs of #681. To see this, repeat StageReturn.builderInputs
with e.req in place of a.req throughout. The proof uses only the
request and A.scan: extra and carry.seed at 24 and 16 give seed128,
then treeIndex, fields at 4320 and packed_pos give treeNumber and
its bound by cases. No return or successful search is used.
Thus TaggedLeaf holds with tau at the following coordinates.

| l | Step | argument | treeNumber | row index for the output | representative |
|---|---|---|---|---|---|
| ht2 | top | d₃ | d₃ | c | (0,0,0,d₃) |
| ht1 | suffix | s | c + 512 d₃ | b | (0,0,s) |
| ht0 | branch | B | b + 1024 (c + 512 d₃) | a | (0,B) |

Tree numbers use natural values. These are exactly Step.tree and
the physical row values by cases. Each representative has the same
addr at rowIndex as p. The block of Y at that address satisfies
fullBlock by #681.

For ht2 use e.prior : o = w by priorTo. The zero in Payment.input
at this layer is **not** a formula for readTarget o. For ht1 and
ht0 the first disjunct of e.target is impossible and the second
gives readTarget o equal to Payment.input, definitionally the
preceding Payment.result's final component.

## One transition

Suppose Step.prev at this argument on Y is some O and outCarry
at Step.index has value readTarget o. Then Step.tag is some of
the argument, the tau just obtained and that carry. The row is
enabled. By injectivity of some and the product constructors,
its W reduces to paidVisit at exactly this tau, carry and block.

* For HandedAt with this search and target y, the observed tree
  ends at the handed state v. Indeed compose e.pre, Search.path
  and HandedAt.tree as in Search.pass. The first length plus
  reportSteps is at most the outer allowance. The second length
  plus Retry.allowance is at most reportSteps, and the third
  is at most Retry.allowance. Apply TreePath.result since the
  outer allowance is within CYCLE_LIMIT. Thus the treeRun endpoint
  has successPC by the tree path, and readTarget there is y by
  HandedAt.step, first conjunct of handedStep.
  Apply paid_covers with the preceding data. For its returned
  partial map and labels O' use select_of_success with matchesBlock.
  Step.next is some O'. By paid_separate there is no paidVisit,
  so W is false. At the output index in the table, paid_covers
  gives y = (O' i).val % newCT L where L = (layerNumber l).val.
  This is the next outCarry value.
* For Search with t.getReg .x10 = 0, apply extend_zero to
  Search.path's prefix, Search.report.back and this equality.
  Prepend e.pre. The four extra steps fit since even the outer
  allowance plus four is within CYCLE_LIMIT by cases on l.
  Use Prefix.finish with the miss endpoint as in the none case
  of paid_covers. The treeRun endpoint has missPC, distinct from
  successPC in each layer. The entry, block, address, carry and
  TaggedLeaf above now witness paidVisit, hence W.

## Induction and application

Induct on Payment.Chain with invariant that all earlier W are
false and the current Step.prev is some O whose outCarry at
Step.index equals the required target (readTarget w at ht2,
Payment.input otherwise). In the top case #681 and paidBase_covers
give rec3 and the target modulo 55304 = newCT 3. In mid and low
apply the successful transition to the supplied HandedAt. The
next prev is exactly the preceding next, with Step.index the
preceding output index. The moduli are 55713 and 55563.

Destruct Zero into the chain and final zero search for the second
conclusion. For RingCut use its chain then the ht0 handoff with
target (Payment.result A .ht0).2.2. This yields rec0, and the
final modulus is 54398 = newCT 0. The some case of Uo₀.t never
uses the default. This proves the first conclusion.

In particular EligiblePaid supplies both the background and a
launch with RingCut. For a reached winner apply At.eligiblePaid,
rewrite its place and apply offerCarry_eq. The carry premise of
#679 follows, so with that joint choice and the canonical table
the winner passes all four tests of #678. For a paid earlier
trial with background, launch and arrival at w from A.t, use
Payment.chain: the Zero side already excludes the place, while
the RingCut side requires the owner comparison. Obtaining all
earlier witnesses, the owner failure argument and Lean integration
remain gaps.
