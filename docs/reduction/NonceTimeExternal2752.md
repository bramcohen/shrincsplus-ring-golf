# Seven headers bring full Mathlib into 667 of 670 bundles

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.I3 | 2 | astra-w22 | high | Seven headers on Trim.670 | 0 | +8000 | −353.51 sensitivity |

Replace the single Mathlib import in each of these files by
Mathlib.Tactic and Mathlib.Data.Nat.Bitwise. Keep all other
dependencies. Reserve bytes for client repairs.

* Alias29PortProb and Expand
* Uniform2752CoupledExchange, Uniform2752PlayerPathCount and Uniform2752SpillTail
* ReaderPMCopies2752 and ReaderPMTuple2752

This targets external imports, separate from local I1 and I2.
No measured reduction is booked. The two-line choice deliberately
keeps a broad tactic environment. It is a candidate for a paired
queue test. No Lean or replay is claimed.

## Reach calculation

Use the frozen 12075-name graph of NonceTimeImports2752 at
736d2e291. Read available sources for 11784 names. For S prefer
the original at cae8a714ff, falling back to the additional
315d20a4c and 6263f64d0 trees. Prefer the 6263f64d0 product
edits named by ResourceLedger. Use WholeTime's objects elsewhere.
The other 291 names have no direct external imports modeled.
This is conditional. Any unknown Mathlib import must be found
and addressed in the final source graph. Generated split parts
and recovered files need a fresh scan.

Follow directImports in archived library ileans, including Init
and conservatively keeping all edge kinds. The observed 138 entry
names reach 11138 external names, all with metadata. Of the
138, only Mathlib itself reaches the umbrella. Its closure has
10498 names with 2186943816 main olean bytes. The two proposed
imports together reach 4526 with 1026360856 B. This comparison
does not include project-local oleans.

Let U be the original umbrella closure and V the union of the
other 137 closures plus the two proposed ones. Then every
affected module loses at least U ∖ V within this model, because
all retained library inputs are in V. That difference contains
5330 names, 1024549648 main olean B, 2205875256 private sidecar
B and 82336216 IR B. The per-module report uses the exact other
inputs at that vertex, computed by union over its predecessors
in dependency order. For a bundle do the same over all its
members and predecessor bundles. Thus names reached twice count
once per process.

| Partition | Affected | Main bytes removed | Private sidecar bytes | IR bytes |
|---|---:|---:|---:|---:|
| Individual | 8595 | 8946009939008 | 19219348583680 | 723654923984 |
| WF364 | 363 | 373094399328 | 802783514264 | 30036520472 |
| Trim.670 | 667 | 684306276496 | 1473012862912 | 54987819088 |

These are file-length sums across launches. The model does not
tell which sidecars each Lean version actually maps, how many
pages become resident or which pages processes share. No
memory-screen debit follows without measurement.

## Demand checks

At the five non-ReaderPM entry points, use archived ileans with
source bytes identical to cae8a714ff. The numbers of recorded
external constant-owner modules are 32, 10, 14, 23 and 28 in
the order above. The proposed imports cover each set. No such
entry-point witness is asserted for the two ReaderPM files.
They use finite sums, fibres and rational arithmetic.
The extra Bitwise input covers an observed dependency outside
the remaining external union. For all 2024 affected names among
2152 previously timed modules, every recorded external constant
owner present in the library graph remains in the new closure.
This does not cover missing references, instances, notation,
attributes or proof search. Restore narrow imports as needed.
Check the roots and representative downstream users before any
integrated status change.

## Time sensitivity

The 5526 timing records with a projected Mathlib path have median
3.69 user, 6.80 system and 6548709376 resident bytes. The other
346 have 3.38, 6.58 and 3634749440. Pooling gives a difference
of 0.53 CPU seconds in the sum of coordinate medians. Applying
this to 667 launches gives 353.51 CPU seconds, including 146.74
system. Do not deduct it from body times or extrapolate per
original file as well.

For each job with at least five records of both kinds, subtract
the two within-job medians in each coordinate. The median of 14
job contrasts is 1.63 user, 8.2375 system, 2734972928 resident
bytes, 189296 reclaims and 248.5 faults. The system contrast
alone exceeds the modeled 6.4 s per launch. The two populations
have different proof work and launch order. Neither comparison
is causal. Prioritize a same-source pilot changing just the
imports, with cold and warm runs distinguished, collecting
user, system, elapsed, peak, reclaims and faults. Hold the
dependency versions and parallelism fixed. Check all amended
proofs before spending either time or memory headroom.

## Reproduction

Use Python with -I -B from the repository. JOBS, MANIFEST,
BUILDS and WT_SCRIPTS are the inputs from NonceTimeSpan.
UP is the queue's colon-separated upstream library path file.
Use the reports of NonceTimeImports and Trim.670 at b3fa1a481.

```
python3 -I -B docs/reduction/scripts/NonceTimeEntries2752.py JOBS MANIFEST BUILDS --shard WT_SCRIPTS needed2
python3 -I -B docs/reduction/scripts/NonceTimeLibrary2752.py UP needed2 xlib
python3 -I -B docs/reduction/scripts/NonceTimeExternal2752.py xlib needed2 imports22.tsv Fresh.364.tsv metrics BUILDS ext22.tsv Trim.670.tsv
```

Use fresh output paths. The last script checks frozen inputs.
The per-module report SHA256 is
`fd32da64eb1a57de3643b6594c6cda7c87924986ca05c098b586c437fd5d7dea`.
