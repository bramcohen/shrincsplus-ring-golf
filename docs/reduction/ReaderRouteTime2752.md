# Build time on the 41 integration roots

**The Int3i sample cannot establish the 36,000 s gate.** There are
9,194 distinct local dependencies including the roots on d567274d44.
Only 421 have successful fresh Int3i timings at the same source and
dependency trace. Their totals are 17,949.46 s real and 6,959.06 s CPU.
Allow 60 s for repaired Direct and use the 5.35 s Int3k measurement
for repaired ShrinkMaskColumns2752. A serial replay at those wall rates
leaves 17,985.19 s for 8,771 other modules, or 2.05 s each before
overhead. That is a break-even test. The parallel schedule can overlap
work. With the untimed modules assigned zero time, the longest weighted
path after both repairs is 1,507.10 s. Neither calculation predicts the
full cold build. The 41 queued roots are the timing scope here. FullRoute
is a separate conditional forecast with future source substitutions.

## Scope and evidence

Read the probe lists for P-20261231T153250-primary-int3m and int3n.
The respective 21 and 20 roots reach 8,520 and 8,970 modules after
excluding the generated probe wrappers. They share 8,296 modules.
Read committed src blobs at d567274d446ca8cf5e1454e2cc4c305627e170eb
and the 669 supplemental modules from the staged job sources. Verify
SHA256 against both manifests. Follow column-one import lines as in
the queue, then require each closure to equal its complete manifest
minus the wrapper.

Int3i P-20261231T123730-primary-int3i was withdrawn. Its manifest has
8,376 entries including the wrapper. All 423 fresh logs are on the new
route. The other 8,771 names include 5,318 cached, 2,634 without a
timing despite build status and 819 outside the Int3i manifest. Exactly
two timed modules changed trace and source. ShrinkMaskColumns2752
failed with rc 1 and Direct timed out with rc 124. Use the matching
Int3k trace and artifact for the former. For each Int3i timed file
check the staged source against its manifest SHA256. Read real, user
and sys from the log. Require trace and olean for successes. Use
build.out for exit codes. Its 3,627 s for Direct includes overhead
beyond the 3,600.09 s process measurement. No extra load-slot wait
is added.

## Slowest measured attempts

Seconds saved are **local, conditional elapsed reductions**, with two
available workers for each split. CPU is user plus system. Rank 1 is
a censored failure, so its comparison is against the abandoned attempt.
For a successes-only ranking, omit it and append
Alias29ContactsPairGatherQuad46 at 94.06 s real, 49.48 CPU. This has one
packet, so a whole-packet split saves zero.

| Rank | Module | Real s | CPU s | Trial | Local s saved |
|---:|---|---:|---:|---|---:|
| 1 | Uniform2754PairedHighDirect | 3600.09 | 3505.87 | P2 aliases | 3540.1 |
| 2 | Alias29ContactsPairGatherQuad42 | 738.19 | 397.67 | 2+3 packets | 290.7 |
| 3 | Alias29ContactsPairGatherQuad52 | 533.20 | 353.89 | 2+3 packets | 208.7 |
| 4 | Alias29ContactsPairGatherQuad43 | 518.29 | 287.52 | 2+2 packets | 253.4 |
| 5 | Alias29ContactsPairGatherQuad44 | 442.83 | 227.38 | 1+2 packets | 143.8 |
| 6 | Alias29ContactsPairGatherQuad53 | 376.77 | 249.92 | 2+2 packets | 182.6 |
| 7 | Alias29ContactsPairGatherQuad41 | 374.85 | 206.75 | 3+3 packets | 181.7 |
| 8 | Alias29ContactsPairGatherQuad50 | 365.04 | 216.34 | 3+4 packets | 151.5 |
| 9 | Alias29ContactsPairGatherQuad51 | 316.04 | 188.60 | 3+3 packets | 152.3 |
| 10 | Alias29ContactsPairGatherQuad54 | 284.46 | 199.79 | 1+2 packets | 91.0 |
| 11 | Alias29ContactsPairGatherQuad45 | 207.66 | 101.13 | 1+1 packets | 98.1 |
| 12 | Alias29Diff3 | 165.23 | 80.53 | 17 levels vs root (6318/7183) | 48.0 |
| 13 | Alias29ContactsPairGatherQuad55 | 157.12 | 89.39 | 1+1 packets | 72.8 |
| 14 | Alias29Diff1 | 143.99 | 81.68 | 15 levels vs root (6743/8298) | 37.9 |
| 15 | Alias29Diff7 | 143.90 | 80.91 | 17 levels vs root (6318/7183) | 40.0 |
| 16 | Alias29Diff2 | 122.04 | 54.79 | 7 levels vs root (4382/9318) | 18.6 |
| 17 | Alias29Diff4 | 104.17 | 45.91 | 3 levels vs root (3483/6839) | 15.3 |
| 18 | Alias29Diff0 | 101.26 | 45.69 | 7 levels vs root (3258/7668) | 11.7 |
| 19 | Alias29Diff6 | 98.50 | 48.86 | 5 levels vs root (3716/6839) | 14.8 |
| 20 | Uniform2754V4 | 94.87 | 52.71 | 3 levels vs root (4118/9667) | 10.2 |

## How to test the estimates

1. Direct has two exact aliases to P2.z11 and P2.z10, with the
   comparison in ReaderDirectTiming2752. Against the 60 s allowance
   this removes 3,540.09 s of failed work. No successful prior runtime
   is inferred. All existing word checks remain required.
2. For Gather split the packet definitions with their four Boolean cases
   and original agreement proofs between two sibling files. Import both
   directly in the corresponding GatherIndex. Preserve every packet
   name and axiom command. Model a common start cost H = 11.47 s
   (GatherIndex4, the slower of the two measured index files). With
   equal work per packet, groups a and b save
   (real − H) × min(a,b)/(a+b). Unequal packet costs and competing
   workers may erase that gain. Keep the heaviest packet away from
   the larger group when individual timings become available.
3. For Diff and V4 put vector definitions and parameters in a shared
   module. Check the level theorems in one child and root and fee in
   another. Import both at the old caller. Keep the original decide
   checks and signatures. Their statements use the vectors directly.
   Weight each grid by its input cap C, using J.C or the direct rt
   argument for root. The pairs in parentheses are the two cap totals.
   Use H = 10.09 s from SearchSound as a light import scenario and
   reserve 20% of real − H for serial decoding as a sensitivity
   assumption. With totals a and b the saving is
   0.8 × (real − H) × min(a,b)/(a+b) − H. This pays an extra startup
   on the longer path. Neither the 20% share nor proportional grid
   cost has been profiled. At H = 48.37 s (SearchRows) all eight
   estimates turn negative. Time Diff3 first before replicating it.

The 19 successful rows cost 5,288.41 s real in sum. Splits do not
remove checks and can raise total CPU. Their modeled local reductions
sum to 2,023.08 s, **not** a gate credit. Assign each measured node
its process time and every other node zero. Add the largest predecessor
time to the node weight in dependency order. Initially the longest
path through GatherQuad42, GatherIndex4, Registry and Direct costs
4,825.78 s including the timeout. Applying the two repairs moves
the longest path to the Diff3 branch with 36 measured nodes and
1,507.10 s. Applying all local trials reduces that path to 1,459.11 s,
only 47.99 s less. This unlimited-worker scenario omits contention,
cached predecessors, graph rewrites and every untimed cost. Retain zero
verified savings until a cold run measures the actual schedule.

Reproduce with `python3 -I -B docs/reduction/scripts/ReaderRouteTime2752.py QUEUE`
from a checkout containing d567274d44. QUEUE is the buildq directory.
The script reads existing source, manifests, probe lists and logs only.

Run `python3 -I -B docs/reduction/scripts/ReaderRouteFresh2752.py QUEUE`
with those same inputs and the Int3m and Int3n process logs to refresh
the measurements. The script checks staged source hashes and artifact
traces and averages successful repetitions for each module. It reports
failures and incomplete records separately. Before both jobs finish the
totals describe a partial sample. The queue data are external to this
checkout.
