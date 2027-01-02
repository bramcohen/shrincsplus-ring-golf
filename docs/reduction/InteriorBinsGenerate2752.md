# Regenerating the interior sieve bins

## Approach

Use the existing aggregate tables and erasure recurrence in the same import
closure as the reference checks. Keep the row order of the original tables
because downstream calculations iterate over their lists. Preserve the
existing goodE checks for each index.

## Estimate

The measured baseline from summing source lengths of the bundle's
Uniform2752InteriorBandSieveBinsData files at dfd6883db2 is 2,083,316 bytes.
The measured ordering vector alone occupies 26,054 bytes as a hexadecimal
array. Estimated raw saving is about two million bytes. The package delta
requires a separate S2 run.

## Worked reconstruction

Use the dimensions from Uniform2752InteriorBandSieveBinsRef and the
iterators of Uniform2754WorkerThreeEarlySieve.py. For each of the 34
sizes and three endpoint counts, enumerate the gaps in order of first
occurrence in minimal. Within each gap keep the first occurrence of
each column. Store gap plus one in eight bits followed by column plus
one in five bits, with zero ending the column list. The remaining
zero bits end the gaps. This is lossless for gaps through 128 and
columns through 20. Measured by enumeration, this records 2,658 gap
groups and 13,680 column entries.

For index i use the group of size M − i. Ignore gaps below i. For
each nonzero entry of erasV i at d, add the product of that weight and
the aggregate coefficient to low = max(0, g − d). Retain a low only if
the target key has a gap at least that large, omitting the exceptional
gap zero at size three when determining the maximum. For a fixed gap all
d contribute the same sequence of columns. Hence changing the traversal
order of d leaves the first occurrence order at any fixed low unchanged.
Inserting new columns at the end and updating old columns in place
recovers the original series. Traverse low in decreasing order and keys
in increasing order. This is the sum in bins, using the existing aggD
and erasV. The contents are still checked against rowN by the kernel.

Measured by decoding the original streams and comparing all lists to
the Python reconstruction, all 34 indices agree, including 33,951 low
rows and 156,588 column entries. Indices 32 and 33 are empty.

Run `python3 -I -B docs/reduction/scripts/InteriorBinsGenerate2752.py`.
The script checks the order literal against minimal, then hashes the
reference rows for all indices in ascending order as compact JSON, one
line per index. The measured SHA-256 from the original decoded tables
is `d07ce2f0a324b787994a2fba34fed220632c209134687449cde15d815f13e098`.

## Validation

The pinned standalone Lean probe used the actual aggregate definitions,
aggD, the erasure recurrence and generateBins. It printed every row for
indices 0 through 33. Parsing the nested pairs and comparing them to the
original bundle streams gave exact list equality for every index. The
index-zero eval% probe also checked the resulting length of 96 with the
kernel. Neither test substitutes for building the downstream proofs.

Measured by source byte counts on dfd6883db2, the data modules plus the
generator occupy 90,565 bytes, a reduction of 1,992,751 bytes. On main
198a422a32 the 32 changed data modules formerly used 5,003,362 bytes and
the replacement plus generator uses 71,812 bytes. The difference is due
to main storing plain lists and the bundle having an existing packed
representation and split proof files. Both original row lists gave the
same digest. The generator in the main projection includes the local
natural-number literal instance already present in the bundle.
