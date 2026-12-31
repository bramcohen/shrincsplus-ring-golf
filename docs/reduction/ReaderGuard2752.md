# Exact 49-lane guard evaluation

Trade RG, 0 μG, allow 16000 B above PB for arithmetic lemmas,
masks and evaluation code. High integration risk. Price only
the remaining guard work after PB. This combines with either
142-bit or 144-bit output. No change to the state, guard fees,
ceilings, scalar roots or support checks.

## Normalize arrivals

At 3390f1aff in Uniform2754.ChainDetailed.Product.CellCommon
take the supported state s and write d = s.x + s.y, h = s.h,
w = s.w, f = q − s.k − d − h − w, n = h + w + f. In the
replayed cells 9 ≤ q ≤ 27 and support gives s.k+d+h+w ≤ 9,
so n = q − s.k − d ≤ 27. Use the same five starting entries
1,0,0,0,0 as arrivals. In the fold replace 79872 by 1664 and
1920,480,240 by 40,10,5. Each transition is linear and its
original coefficients are precisely 48 times the replacements.
Induction on the processed prefix of length t gives the old
vector equal to 48^t times the new vector. The new entries
sum to 1664^t, since each nonterminal input contributes with
coefficients 1664−p and p and the final input contributes with
coefficient 1664. This includes the empty prefix.

For a lane r denote the resulting dot product with its five
original guard fees by N. The original fraction cancels the
common factor 48^n and has denominator

    D = 1664^n · 2^204 = 13^n · 2^(204 + 7n).

Validate every guard fee below 2^245. Thus N < 2^41 D.
The intended rounded answer is (N + D − 1) div D.

## Scalar lemma

Use this Lean statement for the odd factor.

```lean
theorem guardReciprocal (x d : ℕ) (hd : 0 < d)
    (small : x * d < 2^256) :
    x * ((2^256 + d - 1) / d) / 2^256 = x / d
```

Set T = 2^256, c = ceil(T/d), z = x div d and r = x mod d.
Then d c ≥ T and d c < T+d. Therefore z T ≤ x c. Also
d x c ≤ x T + x d < (x+1)T ≤ d(z+1)T using r+1 ≤ d.
Cancel positive d to get x c < (z+1)T. Both inequalities give
the quotient equality even at x = 0.

Set b = 204 + 7n and a = 13^n. First take
x = (N + D − 1) div 2^b. Then x < (2^41+1)a < 2^142
because 13^27 < 2^100. Hence x a < 2^242. Apply the lemma
with d = a and combine the two divisions by Nat.div_div_eq_div_mul.
This proves the exact ceiling, with no truncation of a rational
estimate. The result fits 42 bits and x c < 2^298 by the
quotient upper bound.

## Packed evaluation

For each q,k pack the five fee columns, in order r = 0 through
48, with stride W = 544 bits. Write I for the sum of one at each
lane start. Multiply each column by the corresponding normalized
arrival count and add all five products to (D−1) I. No digit
carries since D < 2^493 and N+D−1 < 2^535. Shift the entire
word right by b and mask to the low 142 bits of each lane.
As b ≤ 393 and b+142 ≤ 544, no neighboring digit is read.
Multiply by c once. Again no carry by the bound on x c.
Shift right by 256 and mask to 42 bits per lane. This produces
the 49 exact rounded outputs in at most 26656 bits.
Use read_field on each packing as in ReaderStride2752.

To compact to stride B in {142,144} use six rounds. Before
round j lane r is at

    (r − r mod 2^j) · W + (r mod 2^j) · B.

Split the 42-bit masks by bit j of r. Leave the zero side in
place and move the one side down by 2^j(W−B). Adding these
words gives the displayed invariant with j+1, because the
low remainder grows by 2^j precisely on that side. Positions
stay at least B apart both within each block and at the
transition to the next. At j = 6 the index r is below 64
so the final position is r B. Read lane zero as top and
the remaining 48 as the panel. Apply the original checks on
the decoded values and the selected padding rule.

## Replay and time

Run `python3 -I -B docs/reduction/scripts/ReaderGuard2752.py --bench`.
The standalone replay checks 13566 representative states, 1210
different arrival inputs, 664734 exact comparisons against the
original five-term formulas, and both compacted forms. Maximum
output length was 41 bits. SHA256 of the ordered q,k,d,h,w and
49 scalar answers separated by spaces with LF is
`4b70e5b0f87b10ac7580bbdde3138579680807b625de9889dd416d1f0ef072a7`.

The Python CPU comparison excluding common fee generation gave
0.7212 and 0.6969 s for scalar output, 0.5463 and 0.5425 s
for packed output including column packing. Both paths cache
arrivals. The pooled ratio is about 0.768. No kernel timing
credit. If half of PB's remaining 0.20 · 17238.08 s really is
this computation and 20% of that half is saved, the sensitivity
is 344.76 CPU s before extra proofs. Never apply the fraction to
all StepG jobs. For a queue pilot compare one guard block on
the same representative set, with and without RG. The division
identity is also useful on its own if wide multiplication costs
more than the 49 scalar comparisons.
