# Submission census for serial bundles

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WEN | 2 high | astra-w20 | Entry count ≤ 1000 including directories, 192–532 modeled | 0 | 0 | 0 |
| WEF | 2 high | astra-w20 | Per file ≤ 8388608 B, largest modeled helper 1604401 | 0 | 0 | 0 |
| WET | 2 high | astra-w20 | Total ≤ 33554432 B, raw inventory fails | 0 | 0 | 0 |
| WEH | 2 high | astra-w20 | Ordinary imports only, exclude alternate headers | 0 | 0 | 0 |
| WSF189 | 2 high | astra-w20 | 45 mandatory singletons + 144 ordinary files | 0 | +59392 | −3083.20 |

Gate rows give no credits. WSF189 replaces WSR283 at the
same split reserve with the launch difference vs 517. No
claim that this file inventory is the final submission.

## Policy and layout

Use Layr-Labs/shrincs.golf at a0ba3289c17b6f1a6d3c54db1ada88383f7c8125,
RULES.md and verifier/check_submission.py. Counting descendants
of the submission root includes directories but excludes the root.
Reserve claim.json (maximum 512 bytes), Solution.lean (model
allowance 65536 bytes including its imports) and one flat
ShrincsGolfCandidate directory. Use ASCII B000.lean and so on
directly inside that directory. No other entries. Thus n helper
files cost n + 3 entries and n ≤ 997. Compare 8990 unbundled
helpers, which would cost 8993 entries in this layout.

Strike any option depending on prelude, alternate module
headers, public import or private import. None is required by
these nine plans. Use ordinary imports only. For helper i > 0
import ShrincsGolfCandidate.B followed by the three-digit
predecessor index, a 33-byte line with LF. Solution imports
the final helper. By induction each helper then sees all
earlier declarations and Lake cannot run two helper builds
concurrently. Keep required permitted external imports at
the head. Only the contract root and its six allowed modules,
Mathlib, ToMathlib, VCVio, RiscvZkvm, Batteries, Lean, Init,
Std and candidate helpers are eligible. Cached Mathlib still
costs loading time. Wider transitive scope can change resolution
and memory. The old timing estimates need fresh measurements
on the chained imports. This plan does not enforce CPU settings
or replace the contest's Lake build and comparator.

## Byte screen

Use the raw ledger sum for each helper, retaining original
header bytes as allowance, plus 14 B per member for an anonymous
section, plus the chain line. Moving existing ordinary external
imports to the head and deleting internal imports does not
enlarge that allowance. Missing or rewritten sources, helper
renames, extra imports, adapters and scope repairs need a new
check. Column four is spare entry count. Last column includes
Solution and claim allowances. The planning inventory contains
11974 members and 67161003 raw bytes. Even the separate
57495176 B partial memory projection exceeds the total policy
limit. Neither figure replaces the full source trade ledger.

| Plan | Helpers | Entries | Spare | Largest helper B | Raw screen total B |
|---|---:|---:|---:|---:|---:|
| WSR499 | 499 | 502 | 498 | 1086375 | 67411121 |
| WSR283 | 283 | 286 | 714 | 1162432 | 67403993 |
| WSR529 | 529 | 532 | 468 | 754099 | 67412111 |
| WSR371 | 371 | 374 | 626 | 782506 | 67406897 |
| 96 members, 18 GiB | 242 | 245 | 755 | 1360319 | 67402640 |
| 120 members, 17 GiB | 240 | 243 | 757 | 1173010 | 67402574 |
| 144 members, 19 GiB | 207 | 210 | 790 | 1409912 | 67401485 |
| 192 members, 20 GiB | 190 | 193 | 807 | 1604401 | 67400924 |
| WSF189 | 189 | 192 | 808 | 1496870 | 67400891 |

In WSF189 the chain and sections total 173840 B before
removing any imports. Replace corresponding ledger allowances
when pricing actual sources. Do not add both wrapper prices.

## Minimum launch count for the fixed memory model

Use WholeSerial with the 10 GiB singleton threshold, at most
256 members per ordinary bundle and 20 GiB active. The 45
singletons are fixed. Other charges sum to 2000660652032 B.
With 7 GiB base each ordinary file has room for 13 GiB,
so at least 144 ordinary files are needed by summing capacities.
The ordered plan attains this bound with maximum modeled
peak 21474754560 B, just 81920 B slack. Thus 189 is optimal
for this specific charge vector and rule. With the broader
9 GiB threshold the analogous bound is 334 + 83 = 417.

Even at 189, TR14 requires more than two CPUs during bodies
if startups take 9.40 serial seconds. Under WholeAsync's
nine-singleton hypothesis flat C56 needs at least 35484.55 s.
If E also consumes one CPU for its placeholder 1325.22 s,
this becomes 36147.16 s, or 36046.99 s even with 0.53 s
off every launch. E's replacement cost is unknown. No
two-thread or replay timing success follows.

## Reproduction

Run WholeEntries2752.py with WholeSerial2752 arguments and
a fresh output stem. It calls WholeFrontier2752 and regenerates
the four WholeSerial files. SHA256 for the five further TSVs
in table order

    b435fe398d451c1361b018e2f3873401acb9b5ef858443607451e69faa991de1
    1f91bfc669ec7c1ff89e1e1329b6ffa72a3d9919911dd329d33451e75936abdd
    2bb07785a1a23d3c0bf8e8b66304d0cfface3f328a726bfe956732b3a48c4379
    6f76bf7cbc84de8015f832d3598b7efe9fe78d8f1a6513d78cfd7be2163ac250
    03530cddf1121b933312069dcc50d2ad1c488dd308058d9c8383054ada349a0c
