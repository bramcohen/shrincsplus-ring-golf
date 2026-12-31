# Ten hours with Product set to zero

**No in the coverage model.** At twelve original files per bundle
and the matched median for untimed files, the rest needs 97986 CPU s.
That is 48993 ideal wall seconds, **12993 s over**. Even perfect
Product elimination cannot cover that scenario. These are sensitivities.
The sample alone leaves positive room, and no measured lower bound
against the final package is asserted.

## What is inside

Start with NonceTimeGate2752 at 60eb660de. Remove Product completely.
The remaining fixed scenario is 29567.0152425 s for G2, G4–6 and the
81-file G8.3 option. In particular the Load family below is the
separate Uniform2754Load recurrence. It is not another charge for a
heavy sweep or low panel.

Use the S names and the R inventories from ResourceHistory2752 at
e4d24fb1c. For this cut remove all 1000 S names matching FinalPProduct
or beginning ProductScalar, five supplier names and the 81 replaced
Verifier files. To the remaining 7609 add the 1238 distinct outside
reader and signer names from groups 3 and 7. No global 1000-entry
claim is implied. This is a pre-bundle inventory.

I scanned 731 completed queue directories timestamped before
20261231T000000. For the S component require the archived source
to match the Git blob at cae8a714ff and its size before S redirects.
Require a successful log and olean, selecting minimum user plus system
per name. The projection and archive can have different dependencies,
especially where a redirected import changes. For additional R names
use the frozen H selection (fastest real success matched to source).
CPU means user plus system in both. This yields

| Population | Names | Worker s |
|---|---:|---:|
| Matched user | 1474 | 28660.43 |
| Same names, system | — | 11097.63 |
| Fixed priced work | separate | 29567.02 |
| Subtotal, unbatched outside fixed work | — | 69325.08 |
| Untimed in the union | 7373 | unknown |

Even ignoring all missing export, replay, memory serialization and
extra proof bodies, unbatched room is 2674.92 CPU s before untimed
files. Treating missing files as free cannot establish a pass.

## Product allowance after batching

Let n=8847, b=ceil(n/12)=738 and a=5.76 s from the matched G8.3
startup sensitivity. Model a file of CPU cost c as max(0,c−a)
body seconds, then add b·a once for launches. The subtraction is
clipped to prevent a negative body. This is generous on tiny files,
and assumes that the bundler actually realizes the target count.
Never subtract a second per-file saving for a reader merge here.
For 1366 measured names outside the substring Load the median is
10.22 and mean 10.9174 CPU s. Assume the median for the 7373 missing
names, giving 4.46 residual seconds per file. At a=7.2 the same
calculation still needs 86339.68 CPU s. Raising the group size to
20 at a=5.76 saves just 1699.20 s. The family sample need not be
representative of missing proofs or bundled imports.

At a=5.76 let r be **residual** CPU seconds per untimed file.
Let L be saved body seconds in Uniform2754Load15 through 21.
For Product, remaining replay and all other omissions together the
available worker seconds are

    6897.5847575 + L − 7373 r.

Subtract any additional serialization exactly once. Negative means
a deficit. With unchanged Load the break-even r is 0.93552 even
with Product zero. If the separate size pilots spend 1355 extra
seconds as in GateVerdict, deduct them from the following allowances.

| Load body cut | r = 2 | r = 3 | r = 4.46 |
|---|---:|---:|---:|
| none | −7848.42 | −15221.42 | −25986.00 |
| 50% | 4258.49 | −3114.51 | −13879.09 |
| 80% | 11522.64 | 4149.64 | −6614.94 |

Thus a useful joint target is **Product plus omissions below 11522
worker seconds** only if Load loses 80% of its modeled body cost
and unseen files average at most two residual seconds. These cuts
are hypotheses. Using the measured non-Load median with all Load
bodies free still gives 73772.18 worker seconds. The earlier
46574.514 Product saving alone cannot resolve this.

## Where to act

All 106 Uniform2754Load files at q=15…21 have matching observations,
24824.38 CPU s, including 2079.60 system. After the launch deduction
they account for 24213.82 body seconds. The seven A modules take
2952.63 CPU, stages 1–3 take 8028.51, stages 4–10 take 12990.46
and the rest take 852.78. Prioritize L4 and L5 of CostTasks at
1430b5574. The prefix record excluding z,tz reuses unscaled edges,
reducing nonscalar requests from 8195425 to 1029441 in ReaderTime.
Keep the per-term rounding correction. Use the adjacent smaller
L3 pilot on the common last three dates, no extrapolation to
date four. Treat overlaps with record reuse by counting surviving
requests. L1 and L2 address the separate host coefficient work.
These are zero μG exact rewrites with high proof and speed risk.
No credit from the raw request ratio. Benchmark Load21A, Stage1
and Stage7 separately with their hits, misses and terminal receipts.

## Audit of GateVerdict at 9449e3f7c

The partial time and memory arithmetic passes under its stated
exclusive scheduling model. I independently read the raw peak RSS
of the 589 retained Product jobs. The largest two sum to 31.441742
GiB. Exactly six exceed 10 GiB and their CPU sums to 7144.63.
Twice the largest remaining peak is 19.9234314 GiB rounded up.
The two largest distinct remaining peaks sum to 19.9211731 GiB.
With fixed durations the six solo jobs imply 2T ≥ W + 7144.63,
about 60271.83 s on the original partial model. This serialization
penalty disappears in the zero-Product model. A redesigned Product
requires new peak and duration measurements.

## Reproduction

Run scripts/NonceRestGate2752.py with python3 -I -B from this
repository. Arguments are the census directory containing cpu and
projection/{sizes,redirects}.tsv, the queue builds directory and
ResourceHistory2752.py with its sibling ResourceSamples2752.py at
e4d24fb1c. Parsed S matches digest including selected jobs is
dcd300ac809ce920a8d1cfb9f1645f96bec103989f2d651b3e540ef13c97050a.
Inventory or archived job changes require recomputation.
