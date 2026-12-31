# Shared header groups after the direct nonce route

Trade N9 is neutral in μG. Save **66415 B and 80 proxy seconds**
beyond 5.10.2.3 in the same G3.3 inventory. This gives 643615 B,
still 119327 B over 512 KiB. The S graph contains none of these
files. Do not apply the savings against its residual gap.

Run scripts/NonceBundle2752.py with python3 -I -B in the checkout
at this commit. Use the 16 removals and eight replacement allowances
in NonceDirectBudget. Inspect the source import lines at 16bdc0301
for ordering only. Bypass each removed name with edges to its
prerequisites. Rescan once replacements exist.

Assign each node the greatest number of outside prerequisites on
a descending path. Outside means outside the nonce prefix. Paths through the 16
removed nonce nodes induce precedence between their neighbors
without imposing a separate level.
Crossing even one outside node between retained nodes strictly
drops this level. Within a level take a topological order, breaking
ties by shared setup bytes with the preceding file. Any contraction
of consecutive runs in that order is acyclic. A cycle would require
constant level and hence only internal edges, contradicting the
ordering of the runs. This relies on the recorded source edges.
Any added dependency or implicit module must be included afresh.

For each maximal run candidate with the same initial namespace
and noncomputable section share the longest common prefix of whole
setup lines. Keep divergent opens, attributes, options and variables
inside a fresh section for each body. Remove all but one matching
outer closing block. Allow twelve bytes per body for section and
end lines. Do not count import savings or comment deletion. Reject
runs without the common opening and closing structure. For a prefix
of i files maximize the previous optimum at j plus net sharing on
[j,i), subject to i−j at most the cap. A singleton gives zero.
For instance PoolScope through PoolComplete form a six-file run
saving 9873 B. The script prints the full N9 plan.

| Maximum files | Runs | Shared B net | Largest original group B | Additional B | Additional s |
|---:|---:|---:|---:|---:|---:|
| 3 | 86 | 94959 | 14894 | 42345 | 54 |
| 6 | 64 | 116271 | 25694 | 63657 | 76 |
| 9 | 60 | 119029 | 30571 | 66415 | 80 |
| 12 | 58 | 120646 | 41383 | 68032 | 82 |

These alternatives replace the earlier 52614 B and 55 s setup
allowance. Apply one second per eliminated launch only in that
specific sensitivity. The global batching model in NonceRestGate
already includes grouping. No further timing credit there. Medium
risk on scope, instance visibility, imports available too early,
command ordering, new consumers, and unknown process peak. Keep
all print-axioms commands. Transcription and queued validation
are still required.
