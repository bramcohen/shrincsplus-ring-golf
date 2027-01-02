# Shared high profiles for loads 17 and 28

## Approach and estimate

Compute the column maxima once at zero initial degree, before applying
the common polynomial factor. Use the same coefficients for both books.
Keep the existing `Verified` and `coversMatrix` checks on the resulting
tables, with the same indices and the same values of `k`, `d` and `i`.

Measured on bundle `a466b0d9b90d1145c0b0153420559362e3935010` by
UTF-8 file length, the four original profile modules total 587,231 bytes.
Estimated replacement size is below 8,000 raw bytes. Build cost is
unmeasured. The main branch lists these modules as missing tables, so
only the integration tree supplies a meaningful before-and-after comparison.

## Worked argument

The constants in this section are exact, taken from `PairLite.fullEntry`,
`Bare.run`, `FastRows.radix`, `nr`, and the two profile ranges.
Let X be the output field base, Y = X^6 and R = 2^256 the working
base. At b = 7 and 9, `starts 16 b` is zero. The respective radices
are 1445 and 2025. For a fixed d, Boolean i and e from zero through d,
form the polynomial

    P_e(T) = sum over a = 0,1,2 of
             T^a * Bare.run 0 0 d e false (T^3) i a.

In the original entry T = X^2. Take the maximum over e separately
at each coefficient of P_e, producing M. The coefficients are
nonnegative. In particular the term involving subtraction in tag one
subtracts the smaller slot polynomial from the larger one. Multiplication
by (15 + T^3)^k preserves coefficientwise order. Thus M times this
factor majorizes every corresponding product. Taking maxima after
multiplication can yield a different table and is not the construction
used here.

Evaluate at R to collect the three interleaved tags. Keep 3(d+1)
digits for M. Multiplying by (15 + R^3)^k gives 3(k+d+1) digit
positions. The scaled coefficient at position j is the digit times
g = radix(b)^(k+d+1). For digits a_j, set s = 365 + 20(k+d).
The two returned integers are

    2 g sum_j a_j
    g (1 + 2^s) sum_j a_j 2^(2sj).

These are the two evaluations at X = 1 and X = 2^s, including the
common multiplier 1 + X. The recursion appends one digit at the low
end, adding it to the sum and shifting the remaining series by 2s.

## Verification boundary

Measured by an independent integer comparison against the four original
`restore` tables. I decoded each mask from the low bit, consuming a
width-w word only on a set bit and multiplying each decoded digit by
the old row factor. I evaluated the eight Boolean cases of `Bare.charge`
at R^3 for each e, then formed the maxima, multiplied the packed number,
and compared every scaled digit and both evaluations above. All 444
rows and 26,868 digits agreed. The largest unscaled digit used 221 bits.
There were 42 shared seeds. I checked that no digits remained after each
declared row length. The first range is k < 6, d ≥ 8, k+d ≤ 17.
The second adds exactly the rows with k < 6 and 18 ≤ k+d ≤ 28.

This finite comparison is a regression check. No equality with a prior
table, absence of carries, or correctness of an evaluator is assumed by
the certificate. The existing kernel decisions must still verify the
reconstructed candidates, including their column bounds. The low and
wide functions remain the original capital and slab computations.

## Measured packed size

Using tools/pack2752.py from 5ef31bf9c4 with --mode s2 --emit-venue,
root Uniform2752CertificateReduced, root declaration certificate_reduced,
and venue certificate Uniform2752Certificate2752.certificate_reduced,
I compared 80971278e9 with the same sources plus the four profile files
from 684622b212bb. This uses the bundle interface to the consumers.

| Measured bytes | Original | Regenerated |
|---|---:|---:|
| After declaration shaking | 66,986,747 | 66,402,203 |
| After Base85 | 64,709,349 | 64,310,218 |
| After minsyntax | 56,642,172 | 56,243,680 |
| Final S2 | 54,095,218 | 53,697,178 |

Both packs have 682 venue entries and no missing textual exports.
The measured saving is 398,040 bytes. This comparison on the available
tree does not establish completeness, elaboration, or venue acceptance.

For attribution I counted emitted member bytes in the original pack,
excluding shared headers and section wrappers. For coalesced members I
counted inner lines including line feeds. I verified the whole pack SHA256
against the uninstrumented baseline. These measured prefix totals do not
represent savings from deleting a dependency.

| Module prefix | Files after shaking | Shaken bytes | Member bytes |
|---|---:|---:|---:|
| Uniform2752LocalFourHM1Caps | 1 | 1,323 | 323 |
| Uniform2754PairedHighQ | 290 | 192,810 | 87,086 |
| Uniform2754ChainCompactHighQ | 3 | 3,343 | 1,905 |
| Uniform2754RimArithmetic | 174 | 619,495 | 479,077 |
| Uniform2754PairedLowProfile | 14 | 593,555 | 403,150 |

The compact high-Q producers already evaluate buildFast. I also tested
transposed differences on candidate78 in RimArithmeticEndExact78Closed2752.
I kept the scale exponents separate, skipped the 2,751 zeros among 3,160
entries and reset the previous nonzero p to zero per row or column.
For each nonzero mantissa x I encoded d = x − a p as twice its absolute
value plus the negative sign bit, using minimal little-endian bytes.
Measured zlib level 9 sizes were 68,458 bytes for a = 0 or 1 in either
order. For a = 1070755200000 the measured sizes were 68,474 by row and
68,410 by column. The best difference saves only 48 bytes before
recording lengths, positions and scales. This exploratory comparison
does not include a Lean decoder.
