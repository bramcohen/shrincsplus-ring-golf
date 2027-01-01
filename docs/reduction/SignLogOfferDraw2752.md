# Ordinary execution inside the three offer callbacks

## Approach

Follow the existing upper draw and split until the screen entry. Check
short pieces by exploring both successors of each direct branch. Prove
the shared division and half loops on images containing just the
corresponding routine. Transport each such proof by its code placement.

## Estimate

The draw costs at most 76 cycles. Searching through row j costs at most
20j + 13. The division call costs at most 658. Both half calls together
cost at most 2393, including setup. Thus the split fits 3070 + 20j.
Every instruction costs at least one cycle. The screen and the maximum
admissible row depend on the same level, so the joint bound in
SignUpperCallback remains available.

## Proof

A Travel witness carries the instruction bound and an ordinary path
avoiding all three lower stops. Concatenation adds the bounds. The
quotient uses at most 46 steps since its excess cost is 12. A short
window includes the words reached by early exits from its correction
branch. Then five steps compare the cutoff, five more on the live arm
compare the carry, and the chosen suffix either returns or loads the
split pointers. The answer is unchanged at every matched instruction.

The row product costs ten cycles in four steps. At most three further
steps decide whether to subtract the product or leave the search.
A subtraction updates both row pointers and costs seven cycles.
Induction on the selected row gives the final divisor and residual.
The divider and half routines occupy disjoint intervals ending below
0x2100, away from all stops. Their existing proofs use only the words
at their stated addresses, so placing them on separate slices proves
ordinary execution even over a variable number of loop iterations.
The half routines write disjoint digit ranges, with the first ending
at 0x42058. Reusing the original rank bounds and register equalities
then gives the same output at the screen entry.

## Lean

SignLogOfferDraw2752 covers the initial draw. SignLogOfferSearch2752
and SignLogOfferDivide2752 reach the first half call. SignLogOfferDecode2752
composes the two calls. SignLogOfferHalf2752 discharges their contract
using HalfUpper.run_at. The original HalfUpper.run instantiates that
same statement with the installed signer.
