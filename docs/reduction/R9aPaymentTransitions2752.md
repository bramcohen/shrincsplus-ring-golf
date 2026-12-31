# Owner transitions from the physical payment execution

## Approach

Use the complete prefix supplied by Front.receipts. The starting
state R is the physical ring entry in Front, after the three
lower records. Use one positive segment from R to the zero caller
or to the input of the selected callback. The definition of
Positive allows the segment to include earlier callbacks. Their
resumes are accounted for inside the receipt induction.

## Bounds and checks

The ring starts at 0x69cc. The three callback bases are 0x7b40,
0x8324 and 0x8b88. The respective caller links are 0x7190, 0x7248
and 0x7300. All six differ from the start, so a prefix to one of
them contains an instruction. A selected exit writes 1 to x10.
A resumed exit writes 0x2000 and requires a zero status. Only
the latter exit resumes. The callback bound is still
12265, supplied by callback_exits in the owner theorem.

## Retaining the operand

On a successful receipt retain the lower frame and count frame
from the current starting state to the selected operand. Also
retain the tree, Ready, Done for that callback and the register
equality at its output. These facts are available in the selection
branch of OfferAgreement.stepReceipt. At this point the prefix to
the operand has length zero and the two frames are reflexive.
When prepending a segment, compose both frames on the left.
Weakening the budgets preserves the witnesses. This does not
assume any frame at the output of the selected callback.

## The four obligations

Take J to be equality with R. Take O at a tree and operand to
require Ready, the owner frame for the scan, and status one on
the actual query. The tree determines its caller row by cases.

1. The initial equality is reflexivity.
2. At a J state use the receipt from R. In the zero case the
   retry cut at 49 determines the caller, its row and x10.
   In the selection case the successful Done implies status
   one by cases on its exit. Transport the ring frame to the
   endpoint in either case using the retained frames and the
   stack pointer there. Convert the physical prefix to an
   arrival and peel its first instruction, using the distinct
   program counters to exclude the empty case.
3. Project Ready and the owner frame, and use the caller row
   determined by the tree.
4. For any callback at O, the Done exit with status one is a
   veto or a selection. Their x10 values are zero and one,
   respectively. Neither can satisfy Resume. No assumption
   excludes a resume at an earlier, unselected callback.

This gives a Transitions witness for the physical search.
The owner theorem uses the given final arrival and halt to
keep its endpoint on the same trace. The Visits witness
counts the exposed segments only. It does not enumerate
the intermediate rejected offers.
