# Additional timed assembly and read references

W21.99 extends the 24 W21.92 modules to 30. The three
additional Wire modules compose installed grid or population
premises into a path. They fit large record interfaces in
§1.1, §4.7 and §5.1–3. They would be expensive proxies for
simple projections. The three Read modules cover middle
lookup, ticket windows and release traces. These apply to
§4.5, §5.7–8 and §8.3. All additional jobs have timestamps absent from
the original sample. GridP and MiddleGate share a job, so the six
modules contribute five additional jobs.

Prefix each suffix with Reader and append 2752. The adjacent
scripts/ReaderExtra2752.tsv has full names, source hashes
and timestamps. ReaderExtraLayout2752.tsv gives the five
W21.92 passes on the exact measured sources. Each rate
below includes user plus system CPU, KB = 1000 B.

| Suffix | Raw B | Layout B | Thm | Def | User | Sys | Max RSS B | s/thm | s/raw KB | s/layout KB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| GridP | 9329 | 8611 | 2 | 3 | 3.87 | 6.53 | 6973440000 | 5.200 | 1.115 | 1.208 |
| PathPop | 14573 | 13356 | 5 | 0 | 6.30 | 8.33 | 6982647808 | 2.926 | 1.004 | 1.095 |
| PopulationGates | 14319 | 13613 | 2 | 0 | 5.07 | 7.84 | 6983827456 | 6.455 | 0.902 | 0.948 |
| MiddleGate | 6933 | 5695 | 8 | 0 | 3.41 | 6.54 | 6963822592 | 1.244 | 1.435 | 1.747 |
| OwnerTickets | 5066 | 4875 | 8 | 5 | 4.19 | 5.61 | 6619807744 | 1.225 | 1.934 | 2.010 |
| ReleaseTrace | 5610 | 5380 | 8 | 3 | 2.95 | 5.59 | 6496649216 | 1.068 | 1.522 | 1.587 |

Pooled extra Wire costs 4.216 s/theorem and 0.993 s/raw KB.
Extra Read costs 1.179 and 1.607 respectively. Across all
30 modules the totals are 148672 raw B, 136727 layout B,
156 theorems, 94 defs and 284.92 CPU seconds. Full rates
are 1.826 s/theorem, 1.916 s/raw KB and 2.084 s/layout KB.
The full module ranges remain 0.314–9.860 s/theorem and
0.651–5.946 s/raw KB.

## Impact on the 552d8ff54 forecast

Using the same clipping and job fraction as W21.98, the
extra Wire set supplies 35580 layout B, nine theorems
and 9.74 clipped seconds. Extra Read supplies 15950 B,
24 theorems and 1.74 clipped seconds. Replace the two
operation prices by the pooled seven-file rates. Use all
other classes unchanged and retain per-row rounding.

| Operation | Original B | Expanded B | Original CPU s | Expanded CPU s |
|---|---:|---:|---:|---:|
| Wire | 649136 | 1125448 | 182.060 | 342.275 |
| Read | 263980 | 268586 | 145.646 | 98.847 |
| Six classes | 1312598 | 1793516 | 551.049 | 664.465 |

Net +480918 B, +113.416 CPU s and zero μG. This is an
alternative to W21.98. In particular the new Wire references
alone average 3953 layout B per theorem. For a central fit
distinguish long dependent population interfaces from
short record projections before generalizing their cost.

Run python3 -I -B docs/reduction/scripts/ReaderExtra2752.py
with the queue builds directory to verify source hashes,
manifest build states, logs, traces, counts and timings.
Omit the argument to replay the prices from the frozen TSVs.
