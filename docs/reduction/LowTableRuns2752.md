# Reconstructing the lower-tree budget rows

## Approach

Keep the existing lines, node parameters, child tables and verification
contracts. Store one run length per line. The line order fixes the
zero-based index. The next endpoint is always the previous endpoint plus
one, starting at one. This proposal covers the linear nodes of
`Uniform2752LowTables?P*` only. It leaves classic nodes and leaves intact.

For the current data, a line has intercept a, slope b and positive scale s.
The node has multiplier m, no offset, zero extra charge and the same
overhead h for every line. With S = 2^64 the check in
[Line.bill](../../src/Uniform2752ReuseLines.lean) at endpoint T requires

    a S + b m (T S + h) ≤ amount s S.

The least integer solution is the quotient of
`a*S + b*m*(T*S+h) + s*S - 1` by `s*S`, rounded down. A run emits
that amount at each successive endpoint, with its line index. No scan
over alternative lines is necessary.

## Estimate and evidence

Run `python3 tools/replay_notes.py low_table_runs`. The check in
[low_table_runs.py](scripts/low_table_runs.py) reads the actual lists,
groups adjacent equal indices, then reconstructs the triples from the
run lengths and line parameters alone. It compares the full ordered list
and checks the final endpoint against the declared node size.

Measured at 27a27266fd559fc0e69faf16868556efc6853f16 by this replay,
all 58,287 rows in 23 nodes agree. The 650 runs have maximum length
1,531. Measured as UTF-8 lists without spaces, the triples occupy
2,022,101 bytes and the run lengths 1,882 bytes. The lines remain in
both cases. Allowing an estimated 15,000 additional bytes for the
reconstructor and calls would save an estimated 2,005,219 bytes on this
path. The price change target is zero μG because the tables agree exactly.

Measured by the S1 venue packer at 17953096b66545ace60eec520c5f2be8699db627
with root Uniform2752CertificateReduced and declaration certificate_reduced,
696ed294df502255cfa79f193d2b179be496ce18 emitted 51,739,749 bytes. With
the certificate changes at 27a27266fd55 it emitted 54,186,837 bytes.
Searching both outputs for each compact list found all 23 in the latter
and none in the former. This can offset new growth. Credit zero against
the earlier baseline. Neither run establishes a gate pass.

## Proof boundary and cost

The current reached-stops adapter imports FreshConcrete through the
pricing route. Its OwnerPrice import brings in HTPrice and the three
LowTables roots, even when the two intermediate pricing modules are
removed by declaration shaking. Short suffixes such as `root` and
`fee` also occur in unrelated qualified references. Import pruning
alone cannot fund the full proof. Each concrete HT coupling in
[HTCouple](../../src/SignLogCapMomentHTCouple2752.lean) explicitly
consumes certified child tables.

A future pilot could materialize one list per node and keep the existing
`check`, `checkLines`, `checkRows`, `Cert.sound`, shape and root proofs.
The checks must still validate coverage, monotonicity, caps, line bills
and all parent uses. The generator need not be trusted for these properties.
Compute the constant and linear coefficients once per run. Estimated
incremental construction work per row is one multiplication, one addition
and one division after precomputing the rounding adjustment. Repeated
kernel unfolding at parent reads could dominate this cost. Start with the
largest node and its parent bill. Elaboration time, peak memory, actual
packed delta and the missing stage suppliers are open. This is a paper
proposal with an integer replay only.
