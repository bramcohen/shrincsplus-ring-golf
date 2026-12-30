# Direct zero status at the six caller tests

These suffix bounds use the 26-slot image. The [capped join](SignLogSlotSwitch2752.md)
adds five instructions to the same prefix allowance.

## Approach

Start at a caller with x10 zero and arbitrary scratch registers.
The first branch skips the rejection for status four. The second
falls through to the failure jump.

## Estimate

Four instructions reach the handler. Reserve 49 instructions in
total for dispatch, the failure record and live restoration.

## Proof

Check the fetched instructions at each of the six caller PCs.
The only register written by the tests is x6 and the jump preserves
the stack and memory. Thus the incoming retry frame and saved
path survive. Compose the four-step trace with the incoming
exit link and use the ordinary failure-prefix result.
