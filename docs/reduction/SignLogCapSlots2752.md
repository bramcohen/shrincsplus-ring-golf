# Paid limit at 2,752

## Approach

Take the four instructions at 0x1450 as a code window. Read the
whole paid word with x2 at 0x18d0 and compare unsigned against 15.

## Estimate

The last payment reaches rejection after three instructions. Any
smaller paid count reaches the resume entry after four. No hash
or memory write occurs here.

## Proof

Execute the two initial instructions symbolically. The branch's
unsigned test is equivalent to the natural comparison on the loaded
word. At 15 the branch goes directly to 0x136c. Below 15 it falls
through to the unconditional jump from 0x145c to 0x11cc.
