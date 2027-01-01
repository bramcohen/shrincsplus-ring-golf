# Timing through the third lower tip

[Returned.third_exact](../src/SignRouteTipThirdCost.lean) begins at
the seek reached after the first parent insertion. It takes the
[42-step descent](SignRouteTipSibling.md#read-only-descent-to-a-new-tip)
and reduces the HASH answer for leaf two. The trace ends before
inserting that answer into the vacant list.

| Layer | Descent instructions | Draw instructions | Total instructions | Total cycles | HASH blocks |
| --- | ---: | ---: | ---: | ---: | ---: |
| HT0 | 42 | 44 | 86 | 218 | 1 |
| HT1 | 42 | 60 | 102 | 363 | 2 |
| HT2 | 42 | 60 | 102 | 363 | 2 |

`third_prices` checks these totals. `Fresh.Endpoint` relates the
packet and reduced value to the original exported words. `Third.transfer`
preserves the caller's base, link, offer counter and protected memory
across the same segment.

## From a lower request

`loaded_three_exact` joins the [first matched pair](../src/SignRoutePairCost.lean),
the [parent's 68 instructions, 215 cycles and one block](../src/SignRouteTipParentDraw.lean),
and the segment above. It requires the request and its live count
table. `three_prices` gives the exact block counts and cycle bounds.

| Layer | HASH blocks | Maximum cycles |
| --- | ---: | ---: |
| HT0 | 570,415 | 124,931,549 |
| HT1 | 917,690 | 211,255,941 |
| HT2 | 570,418 | 124,932,027 |

The caller can recover the earlier `Returned` witness, the reduced
third tip, and the leaf readback together. The third insertion, later
draws and resumes after declined offers remain outside this trace.
