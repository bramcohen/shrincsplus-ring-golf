# Generate the interior path lookup by descending probes

This replaces the 123801 byte Uniform2754OutsideStoredInteriorPacked
at 315d20a4c. Use the original tokens, reach, lower, wholeJump,
WholeHits, pathRadix, relevantAt and childrenAt. Keep the theorem
interiorPacked and the entire packedOK check.

## Construction

Precompute R[a]=relevantAt a for 0≤a<62. Allocate rows indexed
by a in reverse order from 61 to zero. For each distinct b among
the wholeJump values of R[a] with b<62, store

    V[a,b] = 2^174 · ∑ e ∈ R[b], lower e ≥ 16a+37,
                         (if wholeJump e ≥ 62 then 1
                          else V[b,wholeJump e]).

Here the sum runs over the filtered **list** of tokens. Only the
row keys may be deduplicated. In particular two children with
the same jump contribute twice. A table of 62 lists of pairs
suffices. Build by prepending a row, so before processing a the
row of b>a is at relative offset b−a−1. The evaluation must
share the completed suffix. Use the existing constant evaluation
mechanism of the packed source on the whole table once, followed
by the independent kernel check of packedOK. No generated file
or new evaluator extension is needed.

Define packedLookup p b to return one if b≥62, else zero if
p=0, else V[p−1,b] defaulting to zero. For b in R[a]'s jumps,
WholeHits implies a<b. Every recursive read is at an already
constructed row and at a key in that row. On e in R[b] we
have a<b<wholeJump e. Thus failure of WholeHits a e is
equivalent to lower e ≥ 16a+37. This is precisely the second
test of childrenAt b (a+1). The multiplicative factor is
64^29=2^174. By descending induction, the resulting entry is
packedPaths b (a+1), including one in the terminal branch.
The original length check and the equality on each distinct
jump therefore prove packedOK at every a. This also gives
uniqueness by descending induction on the required keys,
independent of any off-domain defaults.

## Numerical and resource checks

Run `python3 -I -B docs/reduction/scripts/InteriorPackedFold2752.py`.
SHA256 of stdout with LF is
`0d18832db4372e0bb6fbe0c990786dc61bfd92279fafa8f61587b04c1c1648ca`.

The [driver](scripts/InteriorPackedFold2752.py) decodes the original
174-bit fields, including repeated words and predecessor tags,
and compares the entire finite map, including the key set.
All 424 entries match, so even the other lookup calls remain
unchanged. There are 1033 tokens, 2852 relevant occurrences,
15985 child summands and at most 7251 bits per answer.

| Direction | Δ μG | Δ B | Δ s | Risk |
|---|---:|---:|---:|---|
| neutral | 0 | −111628 | +5 | medium |

Use 123628 B after wrapper exclusions and reserve 12000 B for
the complete replacement. If SourceStructure row 9 already
removes 15% of that file, only about 93084 B are additional.
For a sensitivity estimate count 62·1033 relevance probes,
424·64 child tests and 15985 accumulations at 20 μs twice,
rounded up to five seconds. Keep the old check cost. This
assumes shared row computation and indexed reads. Repeated
kernel normalization of the entire builder could cost more,
so check the replacement in the queue before adopting it.
