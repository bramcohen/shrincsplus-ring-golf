# Group 3.3 accounting for section 5

The statements here specify the local input to StepCensus2752
§§10–12. The global gates still require the final queue manifests,
clean timed verification and memory measurements. No passing
measurement is asserted for this group.

## 5.10 Contributions by path

Use NonceResources2752 at 3b62b5bfd. At 16bdc0301 the broad
inventory has 211 + 418 = 629 entries, with 770413 + 1752102 =
2522515 B. In the narrower ledger inventory the four extras
sum to 3349 + 4694 + 5071 + 8174 = 21288 B. Thus the starting
group is 215 entries and 791701 B. The two inventories overlap.
Only the narrower one contributes to the planning totals.

For a fixed packaged revision let M be the final source manifest.
For each group i let Sᵢ be the union of its queue-reported entry
closures intersected with M. Require one digest per package path
and agreement across manifests. Reject mismatches before counting.
For any path x in M the set of incident groups is finite. If it
is nonempty charge the unique least index in the agreed order,
otherwise charge the residual group. This is a partition since
two distinct least indices would each precede the other. Hence
summing bytes or number of paths over the parts gives exactly
the corresponding sum over M. Extra packaged files must remain
in M even if no Lean module reaches them. Use the actual archive
entry list for the separate file-count check in §10.

Let d be original bytes removed, reassigned or shared with earlier
groups and a the new bytes charged here, including transcriptions.
Count a changed file as removal plus addition. The exact update is
791701 − d + a, so fitting 524288 B requires d ≥ 267413 + a.
At 66685 B of hypothesized setup savings it still requires another
200728 + a. Even a perfect saving of 133371 B requires 134042 + a.
No overlap with the proposed measure-group deletions is credited.

## 5.11 Time accounting

For each required check use its path and digest with the dependency
revision, toolchain and phase. The broad historical timing sample
has zero matches. For 629 serial files even with no fixed overhead
57 × 629 = 35853 < 36000 < 36482 = 58 × 629. For the ledger group
use the shared 21-file sensitivity sample. The projected serial
sum is 694.29 × 215 / 21 = 7108.20714… seconds before replay.
Under this scenario, if new work adds t seconds and all reductions
save s seconds, fitting 490 s requires s ≥ 6618.20714… + t.
The unrounded threshold is (69429 × 215 − 49000 × 21)/2100.
Removing 63 s of setup alone leaves more than 7045 s.
These are comparisons under the specified proxy only.

Assign each required check once by the path partition above
and its phase. Timings on a different revision cannot fill
missing observations. The sum of individual durations equals
the integral of the number of running checks, by summing the
interval indicators. Parallel work can make this sum exceed
elapsed time and idle gaps can make it smaller. For §11 use
the complete start-to-final-replay interval including setup.

## 5.12 Memory accounting

The maximum over a finite nonempty set is attained, so checking
all entries against a threshold is equivalent to comparing that
maximum once coverage has been checked. Empty groups contribute
zero. Missing or failed checks remain unresolved. Discard stale
entries after splits, merges or changed dependencies. With two
concurrent slots of at most 10240 MiB each, summing their bounds
leaves 24576 − 2 × 10240 = 4096 MiB for all other charges.
Here 24 × 1024 = 24576 MiB. This is a sufficient allocation if
the remaining charges also satisfy their bound at every instant.
The no-swap condition still requires explicit observation. §12
checks the individual and whole-run peaks on the actual schedule.
