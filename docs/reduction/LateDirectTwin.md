# Two incoming flags in one weighted sum

## Approach

Detailed and middle contributions use the same nonnegative integer
multipliers for either incoming flag. Encode two values as
`min C x + R*y`, where C is a raw acceptance threshold and R is
the spacing between flags. Test the two decoded values against the
corresponding limits. Each accepted raw value must be strictly below C.

## Estimate

For a degree below six there are at most 21 detailed terms, and
there are at most five more middle terms. Check an intentionally
loose envelope with 29 squared terms, a weight bound of
`2^bits * D^n * (16*radix)^n`, and C at most 2^4096.
Even 16 bits per arrival in the coefficient radix, a denominator
below 2^23, and 16 bits per arrival for the radix factor fit inside
a spacing of 8192 bits through load 28. The actual test can use a
smaller envelope when the denominator and radix are known.

## Proof

Maintain a decomposition of the computed integer into two natural
parts. The low part is bounded by the budget. For either part, the
exact target is at most the part or the part has reached C. This
alternative is preserved by addition and multiplication by a natural
number, including zero. The budget adds under sums and scales under
multiplication. Any bound on the budget smaller than R makes both
decoded values exact for the decomposition. A strict comparison
with C then excludes the second alternative, so the original target
is bounded by the extracted result.
