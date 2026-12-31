# Section 5 resource accounting

This is a planning inventory at 16bdc03017977faa4b3db4859452d9187b89bfe6.
The switched security root still needs physical inputs. A final
reachability list and passing resource measurements remain open.

## Byte inventory

Use git blob sizes without running Lean or resolving any imports.
The following two disjoint filename filters are deliberately broad.

~~~sh
git ls-tree -lr 16bdc0301 src | awk '
  $5 ~ /^src\/Uniform2752Nonce.*\.lean$/ {n++; b+=$4}
  $5 ~ /^src\/(Reader|SignLogRetained|R9a).*2752\.lean$/ {m++; c+=$4}
  END {print n,b,m,c,n+m,b+c}'
~~~

| Family | Files | Bytes |
|---|---:|---:|
| Uniform2752Nonce | 211 | 770413 |
| Reader, SignLogRetained and R9a ending in 2752 | 418 | 1752102 |
| Union | 629 | 2522515 |

The largest nonce source is Uniform2752NonceCounted.lean at 6621 bytes.
The other family includes ReaderResidual2752.lean at 44495 bytes.
If all 629 were retained as separate entries, they would leave
31,031,917 of 33,554,432 bytes and at most 371 of 1000 entries before
the remaining submission files. Neither family is a dependency closure.
Some files will be shared with the measure and payment sections.
Additional files with other names are needed.

For the final count take the queue-produced dependency manifest of
the switched root and intersect with the manifests of the actual
section 5 entry modules at the same revision. Identify each source by
its normalized package path, checking a unique content hash per path.
Assign a shared path to its first section in a fixed order. Taking
the difference from the union of all earlier sections yields disjoint
parts, by the least-index property. Their union plus unassigned files
has the same byte sum as the original manifest. Count the final archive
entries separately after any module consolidation. Recompute on the
submitted source tree if paths or bytes change.

## Time

The requested ten-hour gate gives 36,000 seconds. A hypothetical
serial check of all 629 sources with no other cost would have an
average allowance of 36000/629 seconds per file, between 57 and 58.
This is a sensitivity calculation only. The checklist's 20 thread-hour
figure uses a separate unit. Track CPU seconds and elapsed time
independently. In data/build_timings.csv at this revision no module
matches either family. Timings of unrelated files cannot certify this
step.

Match each job to the revision, toolchain, dependencies, check mode and
source hash. For separately measured jobs count CPU time once per
required check. Record wall intervals for the clean root schedule,
including initialization and final checks. Parallel intervals overlap,
so measure elapsed time from start to finish on the root job. The
longest dependency path bounds elapsed time from below and the serial
sum under identical per-job timings supplies a serial comparison.
Neither alone certifies the scheduled run. A missing or cached
measurement stays open.

## Memory

Use the queue's peak measurements on the same module list and retain
units. The threshold 24 GiB equals 24576 MiB or 25769803776 bytes.
For a finite nonempty list, its maximum is at most the threshold
exactly when each member is. Require coverage as well as this comparison.
Missing peaks and pre-split measurements do not count. Check no swap
and the whole-run memory limit separately on the final schedule since
concurrent jobs can overlap. A source-size estimate gives no peak bound.
After any split or merge update the manifest and remeasure affected
checks through the queue.
