# Estimating the full submission

The first table in [the census](StepCensus2752.md) prices one
integrated submission including the outstanding proofs, both
verification phases and a provisional pruning pass. The old
9,880,801 B and 21,221.28 s overruns describe partial inventories.
**The dependency estimate is the largest source uncertainty.**
It is a union across revisions. A new, linked import graph can
remove whole subtrees or introduce suppliers. No complete build
or validated pruned tree is claimed.

## Reading a row

FS gives incremental bytes, build CPU seconds and a per-worker
peak in GiB. Add the first two and take maxima for peaks. The
last resource columns retain the older parent charges and
alternatives. Do not add them again.

| Evidence | Rows | Meaning |
|---|---:|---|
| R | 2352 | Reference class, including files priced from comparable bodies |
| M | 13 | Written file share with matching historical process timing |
| G | 835 | Guess using a proxy class or a missing source attribution |
| B | 403 | Already covered by baseline names or replacement work |
| Z | 586 | 585 allocation entries and the acceptance checklist root |

All 2,745 paper rows have tags. Of these 1,709 use reference
classes, 450 use the reader class as a proxy for nonce work and
586 add no Lean. Of 1,444 stage 5 rows, 643 use reference rates,
385 are guesses, 13 use measured shares and 403 add no charge.
The 789 validated rows remain in the target infrastructure. The
124 measurement checks are separate. Zero for B or Z means no
additional job. A zero CPU component on an arithmetic file means
the family computation is already charged.

## New proof rates

Use successful recorded builds with a matching source digest,
manifest state build, completed trace, olean, one time line and
one peak. Take the median clipped CPU and median peak for each
module and Git blob. Clip user and system separately at 3 and
6.4 seconds as in [Untimed2752](Untimed2752.md). For ordinary
proof references require 1,000 to 60,000 original bytes and a
positive declaration count. The count includes theorem, lemma,
def, instance, structure, inductive, abbrev and class headers.
The lexical size proxy strips comments, trims indentation and
drops blank lines. It is a byte measurement, not a Lean rewrite.
Quoted markers and multiple declarations on a line can affect it.
A new requested declaration is live. Do not apply another
dead-declaration discount to its measured rate.

| Class and example | Module blobs | Declarations | Median retained fraction | S, M, L bytes | S, M, L CPU s | Peak GiB |
|---|---:|---:|---:|---|---|---:|
| A arithmetic, Uniform2752InteriorBandTicks_q27 | 42 | 589 | .954 | 1121, 2549, 3043 | .471, 1.840, 1.994 | 8.79 |
| H heavy, Uniform2752LargeSweepBalance | 204 | 3466 | .941 | 502, 718, 985 | .165, .399, 2.596 | 6.35 |
| P physical, ReaderWriterReplay2752 | 6 | 45 | .911 | 715, 1479, 2148 | .227, .359, .769 | 6.42 |
| R grid, Uniform2752ReaderIssueStrip | 188 | 1336 | .893 | 504, 781, 1217 | .225, .373, .641 | 6.54 |
| S signer, SignLogHT3JoinLazy2752 | 1463 | 10427 | .911 | 670, 929, 1353 | .144, .247, .550 | 6.41 |

The two letters after the evidence code give class and paper
size. Use R for §1 and §4, P for §§2, 8 and 9, H for §3, A for
§6 and S for §7. No matched nonce sample was available in this
extract, hence G for §5. Physical has only six observations.
Use the 50th, 75th and 90th percentiles of module bytes and
clipped CPU per declaration, separately. Add 9.4 seconds divided
by 16 modules and then by median declarations per module for
launches. Use the 95th percentile worker peak of the class.
A join has children and gets half a unit for assembly. This
fraction and the mapping from paper length to percentiles are
judgments. The 69 Walk checks use the measured class retention
fraction on their prior 7,590 or 7,591 byte estimates. The
selected fast Walk path already carries the numerical bill. Only
proof overhead is additional. The alternative direct 64,453 s
schedule is excluded.

## Existing work and extra imports

The raw two-root S inventory is 53,042,366 B. The signer adds
11,583,518 B and 12,288 B of allowance. Withhold the overlapping
cuts as in [PassBalance2752](PassBalance2752.md). On the lead's
9,013-module public closure the reported dead declarations are
36,879 totaling about 12.6 MB out of 46.7 MB. Of these modules
2,664 lose all live declarations, accounting for 9.85 MB already
inside the 12.6 MB. Comments and layout give 2.59 MB. For the
different planned closure apply the two measured fractions
sequentially to 46,911,215 B less allowance, then restore the
allowance. This is a transfer estimate. The pruning result awaits
a successful queue build. Shorter names, inlining and import
removal get no further credit. No CPU reduction is inferred.

Use module name as the accounting key, stopping at 8,695 S names
and 2,077 additional signer names. The latter match the four-root
portion of SignerBoundary2752 at 90c049b9e. Start with stage 5
citations then additional Lean names cited by paper rows. Use a
breadth-first import walk with all seeds enqueued first. Prefer
the named revision and inherit it for imports. Use available
integrated trees and source blobs for missing paths. This is a
reference inventory. Bare imports, outdated branches, redirects
and declaration differences behind the same name require a
fresh integration check. The resolved union adds 5,255 files,
48,345,743 raw bytes. Of these 370 are directly named in the
walk. Only those claimed by stage 5 are split across the citing
rows. The other files stay in the import subtotal. Share bytes
by quotient and remainder in citation order, CPU equally and
peak at its full value for each user. The 62 heavy rows without
a direct file attribution receive a proxy proof cost. They can
overlap support modules.

Use the stripped source length on each file, and a pruning
discount only on the support subtotal. For 22 unresolved names
reserve the median of 394 measured miscellaneous files, 3,029 B
and 3.13 clipped seconds each plus launch. Include the W2 passing
patch at 9837027a0 once at 202 B before pruning. Both are guesses.
Of the 5,255 resolved files 841 have matched timings. For the
rest scale the median class body by stripped length divided by
the S rate, plus one sixteenth of a launch. Borrow R for
unclassified and nonce files and label those proxies G.
The A and H file estimates total about 14,996 CPU seconds.
Treat them as contained in the existing G2 and G4–6 numerical
charges. This is an overlap assumption, not a replay of that
mapping. A file tag reports the net increment. A mixed share
takes the weakest evidence among its files.

## CPU and uncertainty

Start with the partial 114,442.56 CPU s scenario. Remove the
1,325.22 s failure placeholder. For C and E use two copies of
the median successful scalar sibling CPU among A, B and D
(1,348.24, 1,448.12 and 1,799.90 seconds). This assumes viable
splits and leaves the unsplit failures in force. Add 20,306.13 s
for the 7,258 fixed and 2,019 signer residual bodies of
[Untimed2752](Untimed2752.md) with the 298 archive substitutions,
and 580 launches at 9.4 s. Other residual groups would overlap
the import walk. Module counts differ across scenarios. The
fixed and signer sample serves as a proxy for the missing
baseline work, without a matched cost for every restored path.

The ranges are subjective 5th and 95th percentiles conditional
on a completing build. Use one common uncertainty rank for all
costs, so high overruns occur together. Interpolate the three
resulting quantiles for each reported total. No observed frequency
or calibrated confidence level is implied. The high source case
allows 40% more import bytes, comparable to the 65.05 MB union
when the walk additionally follows legacy validated citations.
The low case assumes large obsolete support trees disappear.

| Assumption | Low | Central | High |
|---|---:|---:|---:|
| Existing declaration removal | 40% | 12.6/46.7 | 0% |
| Existing layout removal on remainder | 7% | 2.59/46.7 | 3% |
| Source multiplier for paper, written, imports | .5, .9, .35 | 1, 1, 1−12.6/46.7 | 3, 1.25, 1.4 |
| Replacement CPU per scalar | 1348.24 | 1448.12 | 1799.90 |
| CPU multiplier for partial after replacement, residual | .86, .55 | 1, 1 | 1.4, 2 |
| CPU multiplier for paper, written, imports | .35, .5, .35 | 1, 1, 1 | 5, 2, 2.5 |
| Export fraction and replay fraction, each | .15 | .30 | 1 |
| Build efficiency after exclusive idle | .98 | .90 | .72 |
| Exclusive idle CPU s | 0 | 7144.63 | 15000 |
| Paired build, serial phase, shared GiB | 17, 12, 2 | 19.924, 16, 4 | 23, 32, 6 |

With build CPU T and phase fraction f, add fT twice to CPU.
Elapsed seconds are (T + idle)/(2 × efficiency) + 2fT, allowing
a serial export and a separate serial comparator replay.
The fractions are provisional pending profiling. Peak adds
shared memory to the maximum of paired build, largest single
worker and serial phase. An estimate above the hard cap describes
demand. It gives no probability of completing without swap.
Historical timings, grouping, extra imports, proof granularity,
peak sharing and phase fractions can all change at integration.
The allocation never enters these calculations.

## Replay

Run `python3 -I -B docs/reduction/scripts/FullScope2752.py DIR`
on the four frozen whitespace-delimited extracts, without headers.
The script pins all four SHA-256 values and verifies every FS
tag and the entire headline. The inputs are external historical
artifacts. Each line ends in LF. Use the following field order.

* refs contains class, module, Git blob, original and stripped
  bytes, declaration count, median clipped seconds and median
  peak GiB. Use one line per module and blob in sorted order.
* new contains first consumer, module, Git blob, revision hint,
  class, original and stripped bytes, declarations, clipped
  seconds, peak GiB and direct flag. Missing timing fields are
  None. Sort by module.
* mapping has the row ID followed by its Lean module names in
  citation order. Preserve original census ordering for stage 5.
* price has module, blob, group and body seconds from the
  historical substitution above in frozen feature table order.

Only the original source observations and replay inputs determine
the rates. The headline does not depend on an allocation target.
