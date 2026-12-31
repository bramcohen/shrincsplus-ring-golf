# Documentation and scope cost for the four signer roots

Use the 2077 owner and four rows from SignerBoundary2752 at 90c049b9e.
They add 11583518 B to S before packaging. Run
`python3 -I -B docs/reduction/scripts/NonceSignerHeaders2752.py manifest.tsv`
against the frozen manifest of SignerClosure2752. Append a file of
whitespace-separated omitted module names to reprice after pruning.
This reads git blobs and counts text only.

| Edit | Gross B | Files | B after dropping largest 100 per row | Model B | Risk |
|---|---:|---:|---:|---:|---|
| SH1 module docs | 479882 | 2033 | 309923 | 300000 | low |
| SH2 declaration docs | 241528 | 664 | 124463 | 120000 | medium |
| SH3 join simple opens | 16915 | 1584 | 14800 | 14000 | medium |
| SH4 relative restricted opens | 24809 | 839 | 13829 | 13000 | medium |
| SH5 autoImplicit per bundle | 60240 | 2008 | 57240 | 50000 | medium |

Each spends 0 μG. Credit zero seconds, including for SH5 which assumes
the same bundles as the separate import estimate. No launches disappear.
No proof, machine, distribution, cost bound or security parameter changes.
All prices are conditional on validation. For each row reprice down
after other cuts using the residual tail, capped at the model amount.
The full 497000 B leaves 9092801 B over against GateVerdict2752 at
02b9886df alone. Without bundling take at most 447000 B.

Keep original sources with docs for review. Only in the submission
copy remove whole top-level module and declaration documentation
blocks with no accompanying code. Keep copyright, license and author
notices and all axiom diagnostics. The count includes their preceding
doc blocks only if those blocks independently pass the screen. Ignore
1698 B of ordinary comments. Verify token boundaries and doc consumers
including inherited docs and extensions consulting environment metadata.
Preserve required documentation. Restore any ambiguous or mixed lines.
Do not count comments again in proof or spacing estimates.

For SH3 replace each newline followed by plain `open ` between adjacent
simple opens with one space. This saves five bytes per boundary. Keep
order and require the same resolved namespaces and scope effects on
each command. Exclude scoped, selective and renaming commands. For SH4
only consider selective parenthesized opens. Inside a namespace with
prefix Alias29.U2752, try dropping that prefix from a longer namespace
path. Keep at least the final component. Resolution may prefer a local
name, so compare resolved declarations and restore on any mismatch.
The namespace stack and comments are lexical screens, not a Lean parser.
Neither row overlaps the imports, section wrappers or identifier
substitutions in SignerResourceTrade2752.

For SH5 start each of 117 bundles with autoImplicit disabled after
imports, before the per-file sections. Charge 3510 B for copies,
leaving 53730 B after 100 reversions before rounding down. Only remove
a sole matching option command when it dominates all affected declarations.
For exceptions explicitly restore the original default inside the file
section and keep its own options. Budget any such additional commands
from the reserve, reducing credit on overflow. Check the same effective
options at every declaration. Reprice for actual bundle count. For all
rows require identical elaborated constants, relevant attributes and
axiom reports and a full clean verifier and kernel check before adoption.
