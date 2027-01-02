# Factoring the retained rank proofs

## Approach and estimate

Run `python3 -IB docs/reduction/scripts/size_shared_proofs_2752.py OLD`
where OLD is the RT-01 R4 src directory from SizeShakeAudit2752.
The script takes the unquoted lemma and theorem fragments defined in
SizeRepeat2752 and measures UTF-8 bytes before R1.

| Family | Modules | R4 B | Split proofs | Proof B | Contain decide |
|---|---:|---:|---:|---:|---:|
| LargeFirst | 446 | 1,252,579 | 1,106 | 370,178 | 116 |
| Retained | 63 | 509,833 | 583 | 151,228 | 229 |
| Sweep | 23 | 535,249 | 141 | 300,398 | 68 |

The largest group after replacing decimal runs has four members,
poly0_eq through poly3_eq in Uniform2752RetainedRankPacking.
Measured total body size minus the largest member is 4,779 B.
This is an optimistic estimate for sharing those three copies
before paying for a common lemma and its applications. The 103
and 90 repeated short decision proofs identified in the next
groups check different propositions. Sharing text alone would
not discharge those propositions.

## Worked argument

Each application of pick_spec generates 16 cases. For a support
index a and representative value r, assume representative z = r,
c ≤ 33 and m ≤ 14. A witness checkProfile r D k table ix = true
becomes a check at representative z by rewriting that equality.
The existing profile_digit lemma at support bookSupport a now
computes the requested inclusive count. Rewrite fastSum with
fastSum_eq before that application. This gives the same quotient
and remainder at base 2^800, for arbitrary h. Keep a and r
independent because the fourth polynomial uses index 3 and
representative 8. Each of the 64 applications retains its own
validity witness. No computational check is removed.

## Box validity

The same screen identifies 14 LawBox.Valid proofs, with measured
excess body text of 2,389 B and 767 B in two patterns. A generic
lemma can share the introduction of the cell coordinates and
the call to cell_bound. For each concrete box check its M and d
fields as before, and also check M ≤ 15. For m < M, transitivity
gives m < 15, definitionally m ≤ 14. The other hypotheses of
cell_bound are exactly the radix equation, the polynomial digit
identity, the checked segment of length C times M and the coordinate
bounds. The segment witness and digit identity remain specific to each
box. This only changes the proof organization.

Measured by UTF-8 file lengths against bundle e
`a466b0d9b90d1145c0b0153420559362e3935010`, the digit draft reduces
170,334 B to 167,483 B. Adding box sharing reduces this to
165,782 B, a combined raw reduction of 4,552 B. The import check
finds 3,103 local modules, 108 external imports and no missing
or excluded dependencies. Isolated interface tests checked the two
helper arguments with abstract dependencies. These tests do not check
the concrete Lean module. Its build and packed delta are still open.
