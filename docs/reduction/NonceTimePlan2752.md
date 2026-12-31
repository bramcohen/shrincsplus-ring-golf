# Residual schedules with the S dependency graph intact

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T11 | 2 | astra-w22 | high | graph cap 20 | 0 | 0 credited | −1313.28 |
| W22.T12 | 2 | astra-w22 | high | graph cap 44 | 0 | 0 credited | −2465.28 |

Both replace T9 relative to 783 launches at 5.76. Do not stack.
These are projected CPU deltas only. At the 9.40 price in
TR6 and TR7, T12 replaces 517 with 355, saving 1522.80 CPU
seconds. That still leaves TR7 at 79383.39.

## Reproduction

Run `python3 -I -B docs/reduction/scripts/NonceTimePlan2752.py graph.tsv rest8847.tsv`.
Use the frozen S projection graph and the NonceRestGate report.
An optional third argument is an existing output directory for
four fresh plan files. Each line is one block in dependency order.
The script checks input SHA256 and prints full plan digests.

Keep all 8695 vertices and 18084 recorded edges, including the
124 LC vertices as ordering constraints. Use 7485 residual S names
as in TR1. For this experiment everything outside those names is a
singleton of zero duration. Include the other 500 R and 2019 signer
names only in launch projections as 25 and 117 groups. Their
dependency edges and work are outside this simulation.

For each vertex v compute L(v), the maximum count of nonresidual
vertices along a prerequisite path excluding v. Compute start(v)
as longest prerequisite duration excluding v and back(v) as longest
downstream duration excluding v, ignoring launches in both. Give
a measured residual module its clipped CPU body after removing
5.76 s, an untimed one 4.46 s. Total body 34272.17 CPU seconds.

Sort by increasing L, residual before singleton, then increasing
start window. A prerequisite never has larger L, and if it is
nonresidual it has strictly smaller L. Within a common L and type
it cannot have a later start window. Thus only ties remain.
Inside each bucket repeatedly take a ready vertex of minimum
floor(−back / width), breaking ties lexicographically. Group
consecutive residual vertices in each bucket up to the cap or
262144 raw bytes. Oversized individual files stay single, with
largest raw residual file 1917126 B. The script verifies every
edge against the resulting linear order. Contraction of these
intervals preserves acyclicity because every external prerequisite
has strictly lower block index.

## Predicted time for S residuals alone

Charge 5.76 per residual block. Use a work-conserving two-worker
list schedule preferring longest remaining path including the
current block. Ties use block index. Zero-duration singletons
propagate readiness without time. Span is the longest path of
the contracted graph. Idle is twice elapsed minus total CPU.
All times are seconds.

| Cap | Start window | Width | S blocks | With R and signer | Span | Idle | Elapsed | Plan SHA prefix |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 20 | 300 | 30 | 413 | 555 | 15795.21 | 1288.31 | 18969.68 | 178ee14849 |
| 32 | 600 | 30 | 271 | 413 | 16585.24 | 2181.51 | 19007.32 | 774392ea2a |
| 40 | 690 | 0.01 | 229 | 371 | 16797.88 | 2487.65 | 19039.43 | 559894f228 |
| 44 | 690 | 0.01 | 213 | 355 | 17416.01 | 2420.49 | 18959.77 | 168235bc62 |

From cap 20 to 44, 1152 CPU seconds disappear but idle increases
by 1132.18, leaving just 9.91 wall seconds gained in isolation.
Independent ready tasks could fill part of this idle time. Actual
external dependencies could also increase it. Do not subtract
idle twice or add these wall times to a full package forecast.

Use the cap 20 order for a first memory comparison and cap 44
where entry pressure dominates. Both need tests of namespace
isolation, changed imports and peak RSS under paired execution.
The outside singletons require their own bundling and scheduling.
These files are ordering certificates for one graph, with no
claim of a complete package, memory fit or kernel replay.
