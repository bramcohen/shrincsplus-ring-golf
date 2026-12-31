# Short internal namespace components

**QP** targets 20000 B additional at 0 μG, 0 s credited, high
integration risk. Retain long names in the development tree.
The first 80 component substitutions give 35034 candidate bytes
before the 15034 B reserve for unresolved names, lost occurrences
and adapters. Stop at 80 unless a new scan warrants more. The
other 191 candidates add only 7056 B before exclusions.

Run python3 -I -B docs/reduction/scripts/ShortPaths2752.py with
the directory containing sizes.tsv, redirects.tsv and window780.tsv.
Pass an optional second argument to emit the ordered allocation.
Its SHA256 with LF is
f20d69b0ff51d1e19a886d7aa656e1fcbf42ce8ac67d47abe8bdd63d38e2ab46.
The largest single candidate, CoverageSplit, is 2750 B. The top
ten together give 13172 B.

## Boundaries

Use the 2565 residual files of GateVerdict after the signer, LC,
trim and family exclusions. Count at most one copy of an identical
open line per window, ignoring the parenthesized suffix. This
allows removal of repeated whole commands under ReaderOpen. Skip
external roots listed by the script and only propose components
also present in project namespace declarations. Across all 271
candidates this gives 33448 B. In definitions and abbreviations
only, count nonterminal components in dotted paths for another
8642 B. Do not count terminal names, proofs, theorem statements,
options, scope wrappers, comments, whitespace or axiom reports.
This is a lexical screen. A component such as Paired can refer
to a namespace in one place and an unrelated declaration in another.
Do not rename by unrestricted substitution.

## Preservation criterion

Interpret each selected segment at a particular fully resolved
parent. Replace it consistently in every descendant declaration
and reference, even outside the priced set. Preserve the parent
tree and require fresh labels not colliding with any retained,
generated, imported or private names. Use different replacements
for different siblings. Keep all external references, fixed
entry points and public contracts unchanged. Reject candidates
involving unresolved syntax, name inspection, notation, generated
API dependencies or externally required paths. Include namespace
openings and matching ends in the rewrite, charging no savings
there. Coordinate the new spellings with any independent terminal
name dictionary.

For ordinary constant expressions use induction on expressions
while leaving bound variables and universes unchanged. A constant
occurrence is mapped to its corresponding declaration with the
same universe arguments. Application, abstraction, local let and
dependent product commute with replacement, as does substitution.
For projections also transport the structure name and keep the
field index. In declaration order carry the same correspondence
on types and defining expressions. This is a sufficient check
for the ordinary internal references. It does not justify a
source rewrite without checking elaboration, resolution and
generated declarations. Compare resolved declarations and axiom
lists in the queued package. If the root contract or any external
name changes, reject the offending replacement. Recompute on
the final grouping, particularly if replacing window780 by LB670.
