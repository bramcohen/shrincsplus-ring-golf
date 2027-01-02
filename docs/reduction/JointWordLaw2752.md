# Shared rank law for the four books

In a block fix the target turns and a list of distinct named tokens
with starts r=0 (entering) or r=i+1 after a day-i arrival. The arrival
turn is priced separately. Assume the active centers of a draw are
exactly its runs. Write n for Paths.radix b. For any required subset S
of the four local dates, the numerator polynomial counting S ⊆ Unres,
by number of survivors, is

    ∑ target a, ∏ token j, (A(a,S,rⱼ)+B(a,S,rⱼ) Z).

The denominator is n (16n)^N for N tokens. This is a joint mass,
including probabilities of run endings. It does not condition helper
turns on a prescribed survivor count. If the run endings are supplied
separately, use just the corresponding summands of each factor before
summing over endings. In particular, never charge the same run bits
again after inserting this polynomial.

For fixed a define L(M) as the count of indices b' with helper digit
strictly less than a's at each day in M, counting repeated words by
their index. Put T = S ∩ [r,4). Then

    A = ∑ d∈[r,4)∖T, 2^(3+r−d) L(T ∩ [r,d)),
    B = 2^r L(T).

Indeed on divergence day d, Resolves holds whatever the ranks. This
excludes d in T. On prior active days Resolves fails precisely on the
strict comparison above. Later days have no center from this token.
Among 16 padded turn words, the r prefix and 3−d suffix bits are free,
the others prescribed. With no divergence only the prefix is free,
including all four bits when r=4. The padded bits are counting devices
for the extracted run probabilities, even when their actual values
were used for other prescriptions. For distinct tokens, the independent
rank indices multiply **at fixed target**. The target sum is outside.
Since digitAt uses t%4, ordinaryAt identifies the relevant coordinate.
Renaming distinct tokens within a block extends their assignments in
n^(q−N) ways, canceling unused indices. Between blocks the vector
coordinates are separate, so renaming need not agree across blocks.

For an ordered extra date allowed anywhere in a support J take the sum
of its four possible factors restricted to J. Raising that sum to r'
counts r' ordered extras. A forced day contributes its single factor.
This is exactly the polynomial input to Core.gridAll, with the first
factor for each key used for all entering tokens. One can construct
Profiles by mapping each target index to its five pairs with multiplicity
one and coalescing equal keys by addition. Distributivity makes the
coalescing optional for correctness. The forbidden-subset inversion in
JointWideRows then gives exact mask counts.

## Independent count

Run python3 -I -B docs/reduction/scripts/JointWordLaw2752.py from the
checkout. The SHA256 covers stdout. For each of the 16 lower-digit
masks, 5 starts and 16 required subsets, scan all 16 discrepancy words
by the actual resolution rule. This uses 20,480 one-token simulations
and no divergence formula. Weight by the exact multiplicities of all
6,318,700 ordered word pairs in the four alphabets. Compare both with
the reference generator and the literal multisets in CoreCheck.

| book | distinct words | five-pair keys summed over S | source bytes excluding newline |
|---|---:|---:|---:|
| top | 134 | 663 | 41247 |
| second | 180 | 893 | 54872 |
| middle | 375 | 1838 | 122393 |
| last | 315 | 1559 | 104962 |

All 4,953 keys agree. The 323,474 literal bytes are test fixtures.
The estimates in JointFourCosts assume constructing the profiles from
the existing alphabet, without importing those fixtures. This checks
the single-block law. The global extraction and first-row mixture
still require their own arguments.
