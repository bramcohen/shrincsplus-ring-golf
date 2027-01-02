# Shared opens and options inside the existing 780 groups

Trade O spends 0 μG, credits 0 s and targets 250000 B less source
after a further 97565 B allowance for overlap and rejected scopes.
Medium to high integration risk. Keep all theorem statements, proof
terms and option values. This is a lexical estimate for S, pending
queue checks of the rewritten bundles.

Use the order in window780.tsv without moving any module. Compare
only adjacent modules with equal initial commands through their
longest matching prefix starting at the first namespace. Leave that
prefix active across the run, bracket each local body with its own
section, close each local suffix in place and close the common scope
once. This presupposes the same resolved names and matching scopes.
Discard a run if a command is incomplete, an earlier scope differs,
a scoped instance or attribute leaks, a private name collides, or
opening a namespace later would change name resolution. Check these
conditions again after other edits. Each body needs at most 12 bytes
for `section` and `end` on separate lines, so 32 per repeat covers
all bodies for runs of length at least two.

Count only repeated whole lines starting with `open ` or
`set_option `. No namespace, end, documentation or header-edge
credit. This separates O from the namespace-only G0 in
SizeTrades2752 at f5ee41038. Exclude the LC families, Reader,
SignLog, Product, Transport and other likely overlaps by the
explicit pattern in scripts/ReaderOpen2752.py. Missing or excluded
modules are barriers. The script uses same-size source proxies at
445934e31, not proof of identical blobs.

For each existing group, set D(0) = 0. For its first i entries
take the maximum of D(i−1) and D(j) + (i−j−1)(u−32) for
0 ≤ j ≤ i−2 where the last i−j entries fit the run limit and
65536 B, and u counts the eligible bytes of their common prefix.
Every disjoint selection ends in a singleton or such a final run.
Deleting that suffix gives the upper bound by induction, and
appending it to an optimal prefix realizes the corresponding score.

|Run limit|Runs|Repeats|Open B|Option B|Net B|
|---:|---:|---:|---:|---:|---:|
|2|1249|1249|228572|57154|245758|
|5|898|1727|323964|78865|347565|
|10|815|1821|346471|83921|372120|
|20|793|1845|352413|85848|379221|

These are alternatives. Use limit 5. Run
`python3 -I -B docs/reduction/scripts/ReaderOpen2752.py sizes.tsv window780.tsv 5`
with the two census inputs to print the individual runs. The
selection digest is
`a28c371dfacccda3c714693aae4b69f029802f6b98634630655ad1efa603d056`.
For example the five ChainWarmProofQ3Middle modules A through E
contribute 2800 B net. Remove whole runs when their bodies are
superseded, then recompute against the actual submitted order.
