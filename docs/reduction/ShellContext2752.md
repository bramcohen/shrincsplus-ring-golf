# Sharing contexts across the reduction shell

Work in the complete RoleComparison module graph. Include table-labelled
modules if their underlying role is reduction. Keep the original module
names as entry points. Make no inference from an absent user.

## Construction and invariant

Direct each edge from prerequisite to user. Start with all indegrees.
At an outer step emit a ready module. If it belongs to a selected
family, allow further ready modules of that same family with identical
initial context, up to a size and count limit. Recompute readiness
after every member. Stop the block before taking any module with a
different context. Give the first member all original imports outside
the block, deduplicated. Forward every other member by one import of
the first. No other import changes.

After each block, every old edge with both endpoints emitted is
realized by an earlier declaration in the block or by transitive
import. Indeed the earliest block containing the user cannot precede
the prerequisite block by readiness. In a common block, readiness also
gives declaration order. For distinct blocks, the first member imports
the prerequisite by its original name and the user either is this
first member or imports it. The new graph is acyclic by block order,
with first member before forwarders. Downstream users may now see
extra declarations. Restricting roots later can change the cost.

Factor only identical leading commands through the matched closing
scopes. Keep a fresh anonymous section around each residual body so
local options, instances, attributes, variables and opens end at the
old boundary. Preserve checks inside that section. This is source
scheduling, with **no** new Lean proposition. The required Lean
statements are exactly the original declarations with their original
binders, hypotheses and results. No change to μG.

File-private names, imported instances, name resolution, syntax
extensions, generated names and module conflicts can invalidate an
otherwise well-ordered block. Graph order alone cannot certify Lean
elaboration. Split failing blocks and time the entire closure before
booking any saving. The experiment must charge every forwarding file
and avoid adding earlier header, whitespace, pruning or import credits.

## Trial

Use the RoleComparison snapshot, its hand-src folder and --files report.
Exclude every touched shell module in [the first trials](ShellTrials2752.md)
and [the population path](ReaderOnePath2752.md). Stop a group at 16
files or 65,536 raw bytes. Use the longest eligible prefix at the
first available match. Check the union of imports, every forwarder and
acyclicity on the whole transformed graph.

| Family | Groups | Files | Raw B | Planned B | New raw B | Raw saving | Prorated |
|---|---:|---:|---:|---:|---:|---:|---:|
| Transport | 51 | 260 | 777,172 | 455,176 | 613,696 | 163,476 | 95,736 |
| Nonce | 32 | 184 | 678,041 | 533,257 | 550,962 | 127,079 | 100,941 |
| Reader | 32 | 84 | 327,856 | 249,014 | 288,695 | 39,161 | 30,938 |
| Alias | 35 | 183 | 284,321 | 195,140 | 254,141 | 30,180 | 20,717 |
| Trio | 18 | 64 | 219,264 | 150,124 | 200,054 | 19,210 | 13,143 |
| All incl. others | 278 | 1,088 | 3,382,905 | 2,311,688 | 2,915,363 | 467,542 | 319,659 |

Prorate within each block at its old planned to raw ratio, rounded down.
That scenario assumes the old discounts still apply proportionally.
Raw replacements alone exceed the old allocation by 603,675 B.
Book zero. In particular the old Transport allowance already contains
a localized 192,000 B discount. Grouping expensive kernel decisions
such as MEval is a risk even when their source is small.

The disjoint population trial at b1b3122f5 keeps all three GridBounds
conclusions. Across seven planned files its 66,562 raw saving gives
51,231 prorated file by file or 35,522 with old planned versus new
raw. Redirecting the off-plan account path adds 205 raw bytes. These
amounts assume the final composition can use the three interfaces.

Run `python3 -I -B docs/reduction/scripts/ShellContext2752.py DIR REPORT`.
An optional fresh output directory receives the changed modules and
group order. The twelve stdout lines have SHA256
`341a866c36f85cc49f03558508c8815b1c5f7de9d53e5d8a40dfb1fdc1e486fa`.
Sorted module name, NUL, source, NUL has SHA256
`f5f3dee87cc50531123ce762f74538edd9e5f1384587f4802d3af760b6caf98a`.
