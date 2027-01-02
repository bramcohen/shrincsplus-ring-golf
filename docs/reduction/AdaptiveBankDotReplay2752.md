# Exact adaptive-bank dot products

The fast integer product is exact for the stored gain and checked bank
numerator. The gain has form `m * 2^d` with `m ≤ 1024`. The bank
numerator has form `a * 2^e` with `a < 4096`. For an out-of-range read
use `(a,e) = (0,0)`. For the 21-bit payload `x` in range, put
`q = x / 2048` and `r = x % 2048`. When `q < 2`, use `(x,0)` since
`x < 4096`. Otherwise use `(2048+r,q−1)`. These are both branches of
`Bank.decode`, so each representation reconstructs `Bank.read`.

For each coordinate, associativity and the exponent law give

```text
(m * 2^d) * (a * 2^e) = (m * a) * 2^(d+e).
```

The temporary product is at most `4,193,280 < 2^22`. Shift it in an
arbitrary-precision natural and add it to the dot accumulator. Summing
the identity proves exactness at every coordinate of every dot,
including the fine bank's two tags and two output flags and the pooled
bank's two output flags. Zero terms may be skipped. If batching with
`PairedMatrix`, its shifted coefficients must be included in the
radix guard. The 22-bit bound applies to the temporary mantissa
product. For a dot with `N` terms, `22 + max(d+e) + ceil(log₂ N)` is
a sufficient accumulator width for nonempty input.

The gain input is the integer tick on the selected precision grid. A
10-bit outward rounding may first increase an unrounded tick. For
example `1025` becomes `513 * 2 = 1026`, and the single coefficient one
produces a dot of 1026. The fast kernel computes that dot exactly.
`Lookup.product_le` supplies the certified upper comparison to the
physical fine deck, and `Lookup.merged_le` supplies the pooled one.
The original quotient, ceiling, and cap comparisons still apply.

## Independent integer replay

At `2a3215ed5da29177fb4c67402fa3bcd2501de380`, I parsed the literal
`LateDirectTables` heads and bodies. Each 28-bit head gives its low
five-bit length, next five-bit start, and remaining body offset.
Each payload is a 21-bit field. The replay used quotient and remainder
for the factored decoder and shifts and masks for the reference one.
It also replayed every possible 21-bit decode, all 2,097,152 codes.

For each nonempty header I evaluated three gain rows, cycling through
`(0,0), (1,1), (511,7), (512,62), (1023,129), (1024,512)` by the
header index, actual lane index and a two-position offset for each
row. I compared direct arbitrary-precision multiplication against
mantissa multiplication followed by a shift at each coordinate,
then compared both sums.

| Bank | Nonempty heads | Body reads | Products checked | Dots checked | Largest bank shift |
|:--|--:|--:|--:|--:|--:|
| Fine | 4,871 | 37,897 | 113,691 | 14,613 | 337 |
| Pooled | 6,013 | 114,278 | 342,834 | 18,039 | 541 |

All comparisons agreed. The factorization above extends the replay
from these boundary gain rows to any gain representation satisfying
the same input contract. On the same stored inputs this arithmetic
replacement changes the evaluated quote by zero μG.
