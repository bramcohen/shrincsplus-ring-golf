# What the two-CPU forecast covers

At main `12fb3009f`, use **250,031 wall seconds (96,210–1,196,336) and
74,630,907 source bytes (45,362,474–119,085,125)** for planning the full
route. Central overruns are 214,031 seconds and 41,076,475 bytes. Both
low scenarios exceed the limits. These are the common low, central and
high assumptions of [FullScope](FullScope2752.md) applied to current
proof stages. Even the central case assumes successful S ports, pruning,
viable scalar splits and a small replacement for late. A clean integrated
build, export and comparator run remain outstanding.

| Scope | What the PK6 timing experiment covers | What the full forecast charges |
|---|---|---|
| Integration and final assembly | 41 probe roots at `d567274d44`, 9,194 flat sources and 17 dotted, excluding the two generated wrappers. 223 distinct names with fresh process timings from int3m/n, another 765 from matching dependency traces in older jobs. The other 8,223 receive 1.923388 s apiece. | The two-root S plan and four signer roots, including replacements and allowances. The 22 security inputs in the [checklist](../CHECKLIST.md) still need integration. A timed supplier does not discharge its consumer. |
| Final assembly name comparison | Of 8,963 local names at `01f2b8d812`, 8,182 occur in PK6. Only 779 have a process timing (148 fresh, 631 historical), 7,403 are imputed and 781 are absent. In reverse, 1,029 PK6 names lie outside the list (75 fresh, 134 historical and 820 imputed). | The simple parse leaves eight imports unresolved. A fuller parse reported 9,066 names. The extra 103 in the count cannot be assigned without its inventory. Neither list establishes closure of the 22 inputs. |
| Existing source and timing | 409,153,061 raw B in the probe graph. The 988 timed names account for 5,106,061 raw B. Separate inventory counts below overlap this graph. | 46,911,215 B after structural cuts less 14,552,927 B provisional pruning and layout gives 32,358,288 B. Existing checked build costs 209,953 CPU s, including 72,245 s process cost on the residual groups. |
| Additional written modules | 2 of 328 names attributed to stage 5 occur in the probes, neither timed. | 2,446,856 B and 2,684 CPU s. |
| Port and import support | 79 of the remaining 4,927 resolved names occur, 32 timed. All 81 overlaps across both rows also match the recorded Git blob at the probe revision. | 37,057,112 B and 31,572 CPU s. Depends on the S boundary, the 5,255-file cross-revision walk, unresolved-name reserves and assumed overlap with numerical work. Recompute the union after linking ports. |
| Outstanding proof work | No separate allowance. | 2,728,651 B and 4,617 CPU s. Row 6.3 alone currently receives a small proxy. Its old private dependency route would require about 520 MB according to the census. |
| Packaged build | Simulated memory admission over 954 groups. The 35,576 s experiment used just MediumGen to infer kernel share elsewhere. | Add 40,000 B for packaging. Remove 30% of the 248,826.48 checked CPU seconds once, leaving 174,178.53 CPU s. Allow 7,144.63 idle CPU seconds and 90% efficiency on two CPUs. |
| Export | Omitted. | 74,647.94 serial seconds by assumption. |
| Comparator | Included one proxy replay of 2,771.03 s in the 35,576 s experiment. Only 13.47 s came from the observed pair. | One fresh serial replay of 74,647.94 s by assumption. |

The assembly comparison uses names alone. The 8,182 common names carry
64,714,176 raw B in PK6, while the 1,029 probe-only names carry
344,438,885 raw B. The assembly-only side includes the seven vendored
ShrincsGolf modules and ShrinkDepot2752. The probe-only side includes
Alias29ColumnAdvance and Alias29ColumnAfter. A shared name does not
guarantee the same source or dependencies. At least 8,184 assembly names
lack a transferred timing even before checking revisions.

The 40,069–42,033 s PK6 sensitivity used the two High generator pairs
and substituted 84 historical T10 bodies, then 188 historical bodies
including those 84. None of those substitutions matches the full
integration dependency trace. For example, the exact7 source of
Alias29CachedRows differs. These scenarios omit export and give no
bound for the full submission.

The 35,357,969 B in [census §10.2](StepCensus2752.md) prices a selected
portfolio with supplier substitutions and a combined cache. It has no
independent reconciliation against the full import union. Adding the
whole support subtotal to that portfolio would assume zero overlap.
Pairing that portfolio with the PK6 wall figure would combine two
different scopes. PK6 also pays 9.4 seconds per packed group after
clipping startup from individual observations. FullScope credits only
1.72 seconds per eliminated process. Timing transfers need a matched
set of merged helpers on the final dependency graph.

## Reproduction and stale rows

Use the pinned extracts and functions in [FullScope2752.py](scripts/FullScope2752.py).
For each revision pass its census through `census`, `estimate` and
`headline`. At `81909eb8b` all 4,189 tags and the earlier 250,078 s and
74,664,543 B headline reproduce. At `c3086f1b9`, 53 promotions to stage 6
remove 31 zero-cost B tags, 15 Wire and seven Sheet charges in sections
1 and 7, reducing the paper allowance by 34,952 B and 48.502 CPU s.
At `12fb3009f` row 6.3 returns to stage 3. Its calculated tag is
`R-Ticks×0.5 1316 B / 1.115 s / 8.93 GiB`. The checked-in census lacks
that tag, so the script's final verification stops at 6.3. All other
4,136 calculated tags agree. The source and time ranges above use the
recalculated totals before that verification. Promotion removes a proxy
from the model. It does not demonstrate an actual runtime saving.

For the overlap counts, take the distinct module names in the pinned
`new` extract. Intersect them with the union of names in `mapping`
whose current row is a stage 5 proof. The complement is support. Count
each name once even if multiple steps cite it. For PK6, take the union
of the two manifests without wrappers, add the 17 dotted dependencies
and match archived process logs by module and trace. Never sum across
the two jobs for repeated modules.

The sorted 8,963-name assembly list has SHA256
`5da5fd5d4b1d2f0e1c72b2a6d942a253a2113f287c76cb425102e719f52eae08`.
With one name per line, LF terminated, the assembly-only difference has
`690eaf4274bdc1bee7c57f1210442ef9192268bc7492219da751773e95912bbf`
and the probe-only difference has
`aae3d452dd9d048781c5d78bb3e3a56c3bb382db96eff9088dc45c058b93e442`.

W17.PK6 · stage 2 · astra-w17 · evidence above · 0 μG, 0 production B,
0 measured seconds saved.
