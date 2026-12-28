# A small upper table for the shared late rates

The [shared calculation](LateDirectPlan.md) uses the same channels at
many loads. Evaluating each signed rate matrix again for every opening
is costly. A candidate alternative is to check an upper table once
and retain only rounded nonnegative rates. This is a storage and
arithmetic estimate for the 2,752-byte problem.

## What may be rounded

Combine tags 1 and 2 only on the prefix continuation, where both map
to 2 by `Badges.raise`. For pooled rows sum the tags and binomially
merge the splits before rounding. In the terminal tables retain the
flag passed to the price until the lookup no longer depends on it.
In particular do not round the terms of a signed sum separately.

For a positive integer v take the least shift j ≥ 0 such that
v ≤ 4096 · 2ʲ. Round up to the next multiple of 2ʲ, allowing equality,
and store 2048j + ceil(v/2ʲ). For j > 0 the significand lies between
2049 and 4096. At the carry value 4096 the code decodes as 2048 at
shift j+1. Reserve zero for zero. The script checks every code fits
21 bits, with 10 exponent bits and 11 stored significand bits.

## Margin

Write a = 2049/2048. Every rounded rate v′ satisfies v ≤ v′ ≤ av,
since j > 0 implies v > 2048 · 2ʲ. All remaining sums use nonnegative
coefficients. A terminal invoice is increased by at most a. Each
alternative has the same bound, so the minimum of the two does too.

Let X be the shared replay including its extra unit L after rounding.
At block b write m = 11−b. Bound the new column by aᵐ X, **using the
ordinary two ceilings without the extra unit in the new column**.
The unrounded charge x comprises the invoice, the continuation divided
by its scale, and 12. By induction the successor costs at most
aᵐ⁻¹ times the old one. One rate multiplication thus gives x′ ≤ aᵐ x.
At the last block the continuation vanishes. The nested ceilings are
equivalent to rounding the charge up to a multiple of L. This gives

    new column ≤ x′ + L ≤ aᵐ (x + L) ≤ aᵐ X.

The binomial opening is positive linear. At all 66 cells the old
ratio was at most 991799/1000000, and

    (2049/2048)¹¹ · 991799/1000000 ≤ 997140/1000000.

Thus even before the replay there are at least 2,860 ppm left against
the original N. The same argument does not bound the newly rounded
replay with an additional unit on every row. Check that stronger
variant separately by direct integer evaluation.

## What the table still needs

A Lean certificate must associate each code with its split, flags and
degree and prove upper bounds against the defining rates. Either check
zero support explicitly or include all slots. If the kernel uses
packed products, check its carry bounds separately. The code count
below omits indices, absent slots, declaration overhead and proofs.
The result does not establish the 32 MiB gate.

## Integer replay

Run `python3 -I -B docs/reduction/scripts/late_direct_round_rates.py`
with the same prerequisites as the shared check. The 402,108 nonzero
codes occupy 2,111,067 hexadecimal digits before indexing. All 66
rounded openings fit their N. The least observed margin is 7,031 ppm
at width 64 and load 20.

| Charge | Ticks |
|---|---:|
| High direct, rounded rates | 653,547,440 |
| Low direct | 16,334,585 |
| Projected | 89,609,654 |
| Incomplete | 384,789,314 |
| Late total | 1,144,280,993 |
| Remaining under 1,144 µG | 55,289,951 |

The late total is 1,091.272 µG rounded up. This tighter ledger is
conditional on certifying the 66 ceilings of this replay. Retaining
the original N instead gives the 1,142.511 µG column of the
[full ledger](LateDirectPlan.md).

## Timing a group of outputs

The [probe generator](scripts/late_direct_column_time.py) checks d = 0,
1, 2 and 3 separately by summing all splits, tags, survivor counts and
output flags at width 16, block 8, k = 7 and incoming false. Use the
argument `full` for the 544-bit box or `raw` for direct degree-ten
matrix evaluation with 224-bit digits, or `ten` for the short matrix
with the same inner sharing as the full box. These compare sums to integer
values from the replay. An equality of sums does not identify each digit.

| Evaluation | d = 0 | d = 1 | d = 2 | d = 3 | Peak process MiB |
|---|---:|---:|---:|---:|---:|
| Full box | 5.68 s | 9.99 s | 14.9 s | 19.4 s | 9,104 |
| Short raw matrix | 5.91 s | 10.8 s | 24.3 s | 45.3 s | 8,082 |
| Short box | 3.81 s | 5.75 s | 9.12 s | 12.9 s | 4,557 |

These are kernel type checking times from separate theorems. The
process peak covers all four in the same module with minimal imports. The full probe also
checked the residues of the histogram and projection at 1,000,000,007
in 327 and 539 ms. The short matrix alone loses the sharing of the
two inner sums. Reducing the digit width alone did not improve these
timings.

## Indexed layout

[late_direct_rate_layout.py](scripts/late_direct_rate_layout.py) omits
the unused block-zero pool. In terminal pooled rows the price ignores
the outgoing flag. For terminal detailed rows the same holds at total
j ≥ 9. Indeed j ≤ n, so the all-detailed case n ≤ 8 is unavailable,
and either remaining cut is at most 4. Sum over the flag before rounding
in these cases only. Keep both flags everywhere that the price can
distinguish them.

Write T(d) = d(d+1)/2. The pooled rank at load k is T(j)+k with j=k+d.
For a retained prefix split the rank is choose(j+2,3)+T(d)+e because
the number of smaller totals is the sum of triangular numbers. Block
zero stores only d=0. A detailed terminal split uses 4(T(d)+e)+k
because k ≤ 3. Reserve separate slots for family and flag choices.
Within each nonempty row the nonzero survivor indices are contiguous. Check this on the
actual input and store a 28-bit header containing an 18-bit offset,
a five-bit start and a five-bit length. Zero length denotes an absent
row. The two payloads have independent offsets.

| Bank | Headers | Codes | Hex digits, rounded up |
|---|---:|---:|---:|
| Fine | 39,512 | 155,517 | 1,093,049 |
| Pooled | 15,660 | 168,638 | 994,970 |
| Total | 55,172 | 324,155 | 2,088,019 |

Reconstructing rows from the headers and codes, checking all reachable
decoded indices against the rounded rates, and running all 66 openings gave minimum 7,031 ppm
at width 64, load 20. The high direct total was 653,547,370 ticks. Add
16,334,585 low direct, 89,609,654 projected and 384,789,314 incomplete
ticks for 1,144,280,923 ticks, leaving 55,290,021. The original N route
still uses 1,198,008,721 ticks overall. The indexed estimate excludes
Lean source overhead and the certification of the entries.

## Checking decoded rows

Store each stream in blocks of 256 fields, least significant field
first. A shift within one block costs at most 7,168 bits for headers
and 5,376 for payload. This needs 217 header blocks and 1,267 payload
blocks across both banks, before source framing. A header selects a
contiguous interval. Outside the interval the reader returns zero.

For each row compare the decoded value with the exact nonnegative
rate at **every** survivor index from zero through the total degree.
A successful check gives pointwise domination by induction over the
index count. Thus a mistaken offset, a truncation or a collision can
only pass if the decoded row is still sufficient. No correctness
assumption on the encoder or uniqueness of the key is required.
For a prefix row check tag zero separately and compare the sum of tags
one and two with the second code. Since those two gains coincide,
multiplying by the common nonnegative gain and summing over the
indices preserves domination. For a pooled row compare the merged
rate directly. Use the upper rates on the selected suffix itself,
since subtracting two separately rounded prefix sums is unsound.

The [block generator](scripts/late_direct_blocks.py) writes the two
Lean definitions to stdout. It checks the chunk extraction against
all 55,172 headers and 324,155 codes in the indexed replay. Balanced
conditionals select a block by its index. The generated source uses
2,079,486 bytes, including the two selector trees. Many sparse header
blocks have leading zeroes, so the printed numeral count is smaller
than the fixed-width payload count. This excludes the proof modules.

### Prefix certificates

For families 1 through 5 fix the split and evaluate every k from 0 to
10−e−l while the matrix is shared. Each check covers both output flags
and the two price classes separately. Use a separate check per input
flag. There are 5 · 66 · 2 = 660 such checks. For family 0 only the
initial input flag with e = l = 0 needs a table entry. Use the original
long column for its 29 degrees. Keep an exact fallback outside these
domains. The checks need no claim about the sparsity of positive rates.

At width 16, block 8, input flag false, the kernel checked the
generated table at k = 7 in 4.48 seconds for degree zero and 15.1
seconds for all four degree-three splits. The single split (1,2)
for all eight k together took 4.89 seconds. Peak memory for this
isolated sample was 4,459 MiB. These times include checking zero
survivors. They give no bound on the full run.

To transfer such checks to any equivalent block, rewrite its rate
matrix with the six-family identity. For each candidate row a loop
through k implies its comparison for every legal degree. For each
survivor index through k+e+l the short digit equals the corresponding
exact rate. Thus the two row comparisons imply the hypotheses of the
prefix product bound even if the matrix differs beyond that index.

### Pooled certificates

For each family from 1 through 5 and each total d from 0 through 28
use the existing binomially combined column at the representative
width and block. Its exact agreement follows from the signed rate
identity on each split, before applying the common pooled gain.
For fixed input and output flags, check every k ≤ 28−d and s ≤ k+d.
Multiply the resulting bound by the successor price and the
nonnegative split coefficient. Use the suffix identity with unit one
to sum only the terms d ≥ c. At block zero retain the original exact
tail, which vanishes at the initial cutoff.

Define pages starting from zero and apply the shared width at each
step. Replace each branch on the right by its table upper bound.
The invoice, the upward division and final grid rounding are monotone.
This provides the required page inequalities with no simultaneous
assumption about a lower table. The opening tests and invoice proof
then give the same two premises as the exact price-parametric check.

### Regeneration

From the repository root regenerate the table, six prefix and five pooled
certificates and check their bytes against the manifest.

```sh
python3 -I -B docs/reduction/scripts/late_direct_blocks.py > src/LateDirectTables.lean
for f in 0 1 2 3 4 5; do
  python3 -I -B docs/reduction/scripts/late_direct_prefix.py "$f" > "src/LateDirectPrefix${f}.lean"
done
for f in 1 2 3 4 5; do
  python3 -I -B docs/reduction/scripts/late_direct_pooled.py "$f" > "src/LateDirectPool${f}.lean"
done
(cd src && shasum -a 256 -c ../docs/reduction/scripts/late_direct_blocks.sha256)
```

The generator uses the existing late-rate enumerator with verification
enabled. The manifest checks reproducibility only. Each generated row
still requires its own kernel comparison with the defining matrix.

### Small imports for pooled rows

Use the numeric definitions of Gather, Joint and Ceiling in a
separate module. Per input and output flag the 29 total degrees
give 580 checks across the five families. For each, one signed sum
is shared by all k and survivor indices. The sparse point list and
its fold have the same recursion equations as the original ones.
Induct on the scan length and then the point list to identify these
two functions. After rewriting them, the price tests agree by
definition. This keeps the large imports out of the numeric checks.

The opening and 660 short prefix columns all passed. The five
short-family modules took 76.72, 83.22, 87.69, 124.70 and 119.36
seconds including import and file overhead. The isolated build
peaked at 3,894 MiB. Four individual pooled tests took 8.71, 9.00
and 18.5 seconds for family 5 at d = 0, 10 and 28, and 4.78
seconds for family 1 at d = 1. All used false for both flags.
Group the two output flags per certificate to share common factors.

### High direct fee

Use the canonical price record from [the plan](LateDirectPlan.md).
It gives the original sheet by unfolding the date, threshold choice
and page projections. With the two banks checked, the high direct fee
follows from one comparison against the selected numerator for every
width and load 7 through 28. These 66 comparisons remain a separate
premise. The current checked banks supply the prefix rates. The
terminal entries in the same physical streams do not replace any
canonical invoice by this argument.

### Complete numeric prefix checks

All 580 pooled comparisons passed. The 295 pooled probes and 116
fine probes use only propext and Quot.sound. The opening and the five
short families supply 661 fine columns. The 12 generated Lean files
in the manifest occupy 2,155,219 bytes together.

| Pooled family | Elapsed seconds |
|---|---:|
| 1 | 201.85 |
| 2 | 222.61 |
| 3 | 210.72 |
| 4 | 1,043.39 |
| 5 | 810.54 |

The largest pooled build peaked at 6,112 MiB. Together with the
15.23-second opening and the short modules above, these module times
sum to about 50 minutes on a shared machine. This sum excludes table
elaboration, cached dependencies, general proofs, terminal invoices
and full opening tests. It is not a measurement of the aggregate build.
