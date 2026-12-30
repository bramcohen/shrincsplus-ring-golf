# Repeated lazy HT3 bottom requests

[Request.serve](../src/HT3LaunchLazyRequest2752.lean) executes either
image at a bottom seek (frames 206–411) for arbitrary fixed HASH. It
uses `Loaded`, the live list inventory and the following inputs.

| State at seek | Additional inputs | Execution |
| --- | --- | --- |
| Full parent | None beyond PC, frame and full count | Four instructions to the full branch, no HASH |
| CUR clear | [Asking](HT3LaunchLazyBottom2752.md) | Draw from the child given by STEP |
| CUR saved | STEP, cursor, exact child counts and at least one consumed partner | Scan the remaining suffix, then return a pair or request the opposite tip |

[Balanced](../src/HT3LaunchLazyBalance2752.lean) records the lengths
after a draw at STEP `2*k + side`. The drawing child contains `k+1`
records, the other child `k+side`. These equalities let exhaustion
advance STEP and restore `Asking`. A saved row has at most four
partners left. [Arrival.saved](../src/HT3LaunchLazySaved2752.lean)
charges at most 46 ordinary instructions for exhausting that suffix
or at most 185 instructions for a hit including the pair insertion.

A [Service](../src/HT3LaunchLazyService2752.lean) returns with the
new cursor and counts in `Parked`, or reaches the full branch.
[Asking.blocked](../src/HT3LaunchLazyPersistent2752.lean) proves that
a full tip must be the left one with both tip lengths equal to five.
The same per-request ceilings hold with either cursor state, at most
11 HASH blocks, 1,739 instructions and 3,356 cycles.

## Repeated requests

`Aside` records a verified caller execution preserving the parent
list, STEP/CUR and both child lengths. A service on a different bottom
frame supplies this property by `Service.aside`. `Service.again`
uses it at the next lazy seek on the original frame.

[Request.repeat](../src/HT3LaunchLazyRepeat2752.lean) allows the caller
to stop at a successful return or supply the actual intervening
execution to the next request. Each revisit consumes one parent slot.
[Tally.bound](../src/HT3LaunchLazyTally2752.lean) separates the caller's
instructions and blocks from the local execution. With T free tip slots
and P free parent slots at entry, local work uses at most T + P HASH
blocks and 307T + 332P + 68 cycles. Even including a final blocked
request this gives at most 24 blocks, 4,258 instructions and 7,786 cycles.

[first_again](../src/HT3LaunchLazyAgain2752.lean) starts at the loaded
seek on 256. The first pairing takes 162 instructions and two HASH
blocks. After verified caller work returning to 256 the saved row is
empty. Another 30 ordinary instructions reach STEP 2 with CUR clear.
That is 192 instructions, 486 cycles and two blocks plus caller work.
The caller execution itself and continuation past the full branch are
separate obligations.
