# Lower builder and search boundaries at 2,752

## Approach

Split at the return of the leaf builder and at the caller's result PC.
Use the exact builder trace on the installed image. Ask for a report
relative to the request state and a fixed-hash segment from the builder
return to the very same result state.

## Estimate

For each row the two search components are 2C + M and
11(P − c²) + 5120c + 764C + 206M + 14·65536. The input values are
from sections 3 and 4 of `Uniform2754WorkerThreeLogTermination2752.md`.

| Row | Builder blocks | Builder residual | Search blocks | Search residual |
|---|---:|---:|---:|---:|
| HT2 | 570411 | 50701339 | 1530327 | 664545366 |
| HT1 | 917683 | 91808835 | 1293081 | 600436712 |
| HT0 | 570411 | 50701296 | 1296448 | 618190368 |

## Proof

The four prologue instructions save the request index and link and
launch the builder. Its exact trace length identifies the block
count, so subtracting 130 cycles per block from the cycle ceiling
is valid. Bind to the search witness using the concrete return state.
The row block allowance is exhausted exactly. The ordinary allowance
left outside builder and search is 3,082,496, including the four
prologue instructions. This leaves 3,082,492 for entry, transfer,
failure handling and retry.
