# Comparing fresh launches with frozen prices

Use scripts/ProbeScores2752.py with mode `fortyb`, `forty` or `pilot`, followed
by a tab-separated measurement file and optionally a second file for
the paired rerun. Take each file from one thread setting. Use these
seven columns in order.

    module  source  wall  user  system  peak  status

For [the forty](Untimed2752.md) give the full Git blob ID verified
against 70f8e96eeb for the replacement batch (`fortyb`) or
7804c3cce7 for the original (`forty`). Both modes pin SHA-256
of the sorted lines of module, space, full Git blob and LF.
Use the same frozen prices in both modes. For [the pilot](MeasurementProtocol2752.md)
give the SHA-256 of each wrapped file as in WholePilotReport2752 at
7d5042a9a. Use seconds for the three times and bytes for peak RSS.
Only mark a row `fresh-pass` after checking the source, successful
fresh compile, output artifact and axiom report. In TSV mode the script
checks only the supplied fields. Record failures and
cached jobs separately. Incomplete batches have no aggregate score.

The fitted prices printed to milliseconds sum to 470.862 s. The
flat alternative gives 23.20 s. The pilot body prices sum to 74.82
and 248.12 s. Compare these to the sum of the individual clipped
bodies. In each row remove up to 3 user seconds and up to 6.4 system
seconds independently. Never shift unused credit between components
or rows. For example 2 user seconds and 8 system seconds give 1.6
body seconds. For the pilot use the absolute error of the total
as specified in §11.8. For individual modules also report the mean
absolute error and root mean square error. The signed error is
prediction minus observation. The paired deltas are rerun minus
baseline, with the same source in each pair.

If the forty observed bodies total B, replacing just their printed
prices in the initial projection gives approximately
17,643.54 − 470.862 + B. Rounding the forty inputs to milliseconds
can move their sum by at most 0.020 s, in addition to the rounding
of the initial total. The other 8,188 prices stay fixed. This is
a sensitivity calculation without extrapolating the selected sample.
The sum of process walls does not give elapsed verifier time, and
a process peak cannot certify the group memory cap.

## Direct queue check

For either forty mode a job directory can replace each TSV.
The script reads the manifest, build summary and files in that
directory. It requires a successful summary, all forty entries
with state build, matching source and trace, nonempty olean and
one timing and peak per log. It matches printed declarations to
the source commands in order and checks the reported axiom sets
against propext, Quot.sound and Classical.choice. In the replacement
sources 24 files request 34 reports and 16 have no such commands.
Silence on a file with no commands supplies no axiom evidence.

The script checks the batch of source IDs before reporting costs.
For a paired run verify the thread settings separately. Pilot
jobs remain under the three-directory check of WholePilotReport2752
before TSV conversion.

## First fresh result and the original modules

WholePilotB003 passed at one thread and a 16,000 MB Lean limit.
Its wrapped source matches the registered SHA-256, the job has
zero failed modules and all 21 axiom reports pass the standard
allowlist. The process used 120.99 wall s, 98.77 user s, 4.96
system s and 6,919,290,880 B maximum RSS (6.44 GiB).

**There is no measured unmerged control in this archive.** Entry
appears 315 times, Alias29Corners and each of the fifteen
Alias29Eval members 54 times each. Every occurrence is cached.
The 337 manifests have no corresponding timed process logs for
these originals. A cached appearance does not measure a zero cost.
The much later residual fit in FullScope2752 predates this pilot
result and prices these same source blobs. Keep that comparison
separate from the registered TR6 and TR7 scores.

| Shard | Files | Original raw B | Cached occurrences | Later fitted body CPU s | Measured merged body CPU s |
|---|---:|---:|---:|---:|---:|
| B003 | 17 | 253330 | 1179 | 116.092438 | 95.77 |
| B032 | 40 | 188813 | 2551 | 73.319526 | 48.92 |
| B009 | 72 | 90720 | 4028 | 440.348156 | 520.50 |

The later fit totals 629.760120 s against 665.19 s observed.
Its 35.429880 s shortfall masks 124.873808 s of absolute error
summed over individual shards. This diagnostic supplements the
[registered comparison](MeasurementProtocol2752.md).

The B003 gross CPU of 103.73 s is 5.39 times the TR6 forecast
of 19.26 s and 2.46 times the TR7 forecast of 42.10 s. The
body proxy clips the user and system components separately,
giving 98.77 − 3 + max(0, 4.96 − 6.40) = 95.77 s. The later
fit overpredicts that by 20.322438 s. It allocates 113.026469 s
to the fifteen Eval modules alone. There is no reason here to
multiply all later fitted prices by the TR6 error ratio.

Let U be unmerged actual body time, M the observed merged body
and P a forecast. The excess M − P is (U − P) + (M − U).
Without U even the sign of M − U is unknown. For example
U = 80 and U = 110 give opposite signs with the observed M.
The forty-file replacement batch includes Eval5206 and Eval5207
under the Alias29 prefix. Those two observations alone cannot
identify U for all seventeen modules.

For this partial diagnostic use `ProbeScores2752.py contrast DIR JOB`
with the usual isolated Python invocation. DIR contains the pinned
FullScope price file and members extract. In B003, B032, B009
order, take field seven in WB.360.tsv, keeping the given order
within each row. Use src at 7804c3cce, checking all 129 blobs
against price. For each original match the manifest module and
source SHA-256, check the cache state and absence of a timing
log. Emit shard, module, blob, bytes and cached count separated
by spaces with LF. The checker verifies the frozen digests,
aggregates and each supplied pilot job independently. Continue
using the three-job protocol for scoring a complete batch.

## Matched original control

For B003 use the 17 originals at e6ad88d47, each with one
trailing comment relative to 7804c3cce. Use
`ProbeScores2752.py control DIR MERGED_JOB ORIGINAL_JOB`.
Check one thread, the same memory cap and comparable cache
conditions separately. The script rejects a cached member, changed
body, differing axiom reports, missing artifact, mismatched trace
or failed job. It compares the multiset of full declaration names
and reported axiom sets, including empty sets. Matching reports
are necessary for this comparison and do not prove equality of
all elaborated terms.

Let n > 1 and let S be the sum of the n separate process CPU
times. Let M be the single merged process CPU. Restrict both
sides to the requested targets, excluding other dependencies.
Report M − S directly. Negative saves total CPU. Also compare
the merged clipped proxy to the sum of individually clipped
proxies. Clipping after summing changes the estimator.

For sensitivity suppose each launch costs exactly a CPU seconds
with no clipping. The inferred difference in body work is

    (M − a) − (S − na) = M − S + (n−1)a.

Its sign changes at (S − M)/(n−1). If M < S, a launch estimate
below that threshold implies faster merged bodies and one above
it implies slower merged bodies. Thus gross saving and a body
penalty can coexist. The threshold is a sensitivity calculation,
not a measurement of startup. Compare peak process RSS by maxima.
Summed process wall times cannot establish parallel elapsed time.

## Mathlib pilot pairs

Use `ProbeScores2752.py i14 CONTROL TREATMENT` or the same
invocation with `i15`, under isolated Python. This supplements
NoncePairMeasurement2752 at 1ee04a01b with an exact ordered
source digest, trace comparison, job success and probe checks.
Use that report as well for job metadata and page statistics.

| Arm | Control | Treatment | Fresh targets per arm | Expected axiom commands per arm |
|---|---|---|---:|---:|
| I14 | 76bdfb28c | 5c40f162c | 7 | 12 |
| I15 | 39a4764db | 91b41509b | 9 | 21 |

For the digest use the target order in the script and LF lines
of module, control SHA-256 and treatment SHA-256 with single
spaces. Use each exact src file including its probe marker.
The control and treatment differ only in five or seven headers,
respectively. Both include the same two downstream clients.
Alias29PortProb, Uniform2752MarkedTail and Uniform2752ReaderExchange
have no axiom commands in these sources. Count no probe coverage
for them. Report every missing or failed pair separately before
making any time comparison. The two trials overlap. Neither
isolated process maxima nor their differences establish a
simultaneous memory peak for the submitted build.
