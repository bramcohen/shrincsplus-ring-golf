# Partial coverage of the ten minifier controls

At 19:09 UTC on 31 December, only Alias29Images had a fresh successful
measurement in both runs. Its source changed from 75,764 to 66,148
bytes, its CPU time from 14.53 to 3.51 seconds and its real time from
31.87 to 13.09 seconds. This cannot establish the effect of minification
on the full build. The control jobs also differ in dependency traces,
pruning inputs and system load. W21.118 takes no resource credit.

| Scope | Eligible | Original timed | Minified timed | Both timed |
|---|---:|---:|---:|---:|
| Common names | 2480 | 1195 | 154 | 1 |
| Changed source hash | 1652 | 609 | 149 | 1 |
| Requested probes | 10 | 7 | 1 | 1 |

Compare P-20261231T075148-primary-minctl1 at
`959def9a3463801e01f2e5fbb136530dc1d9458b` and
P-20261231T165407-primary-minctl2 at
`8b728652e4ddd4a060cd1fd3030f5d4f8923c6db`. Exclude each generated
wrapper. The first run timed out after eight hours with 1,806
successful process logs among 4,050 names. Every name in the second
manifest occurs in the first. All 217 supplemental sources and 611
other sources have matching hashes. Only one trace matches. At the
snapshot the second job was still running and 153 of its first 154
successes had been cache hits in the first job.

For each log require a build row, staged source matching the manifest
SHA256, a single real/user/sys record, no reported nonzero exit, an
olean and matching trace. Add user and system for CPU. Join on module
name. Restrict both sums to that same set before comparing.

## Smaller control proposal

Use these twenty targets, with the common Alias29 prefix omitted.

| Family | Suffixes |
|---|---|
| Checks and definitions | ContactsReplay, CoverBits, ContactsEval, HeaderPhysical, HeaderTickets, Alphabet, Digest, Map |
| Eval | Eval4000, Eval4002, Eval4004, Eval4006, Eval4201, Eval4205 |
| MEval | MEval4100, MEval4102, MEval4104, MEval4200, MEval4204, MEval4300 |

Each was a cache hit in the first job. Its original blob has the
same SHA256 as the input to pruning. Append a timing comment to each
original source to obtain a fresh baseline. Reuse the twenty existing
minified measurements for 40 module measurements in total. Count only
successful pairs. This caps selected targets and leaves incidental
dependency work to the queue. The selected files went from 187,550 to
184,361 bytes. Their minified logs total 263.29 CPU and 347.45 real
seconds. This sample covers modest reductions and includes repeated
families. It cannot measure the impact of eliminating entire modules.
