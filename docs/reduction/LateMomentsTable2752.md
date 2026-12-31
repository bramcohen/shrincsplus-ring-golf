# Full arithmetic check of the pooled moment proposal

Run the C++17 and GMP pilot in [LateMoments2752](LateMoments2752.md)
with assertions enabled, adding --all after the executable path on the
Python command line. The driver now checks the stored poolTable in
LateDirectTables for every output. Stdout has 199 lines with SHA256
c861909a0c1f4e3d7b8bab47ec24c9f190f905c376d42f051b8dd271c7e4e6e8.
Stderr ends with comparisons 171100.

There are 5·29·2 input columns. For the 91 with R=1 all reads vanish
by reduction modulo one. The other 199 compare both signed totals with
the geometric implementation before combining them as in the proposal.
For each combined total Z truncated to zero below, set T=R^29. Before
step k the quotient is floor(Z/T^k), by induction using successive
integer division. Its remainder A modulo T therefore supplies the
whole block. Dividing A repeatedly by R gives remainder
floor(A/R^j) mod R at step j, exactly Sums.read.

For b=k+d the allowed k run from 0 to b and the checked j run from
0 to b. This gives 20 times the sum of the squares from 1 to 29.
Compare each digit to Bank.read at 1740(f−1)+4(tri b+k)+2i+o.
The parser visits leaves in increasing index order, checking each
internal threshold against the cumulative count after its left child.
Thus each queried chunk in range uses its corresponding leaf. The
28-bit header gives the starting digit, length and body offset. Outside
the interval compare against zero. Inside, decode the 21-bit body
field using the original 11-bit mantissa rule.

All inequalities passed. This checks the arithmetic model on the
stored input. The Lean equivalence proof and timing remain open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.GM | 4 arithmetic only | astra-w17 | LateMomentsTable2752 full stored comparison, incremental evidence only | 0 | 0 | 0 |
