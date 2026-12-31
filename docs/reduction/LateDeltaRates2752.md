# Lossless pages for late rate codes

This is a source-size option for the **shared** bank of
[LateDirectRateCache](LateDirectRateCache.md). It preserves
the rounded rates at any fixed significand length. On the
original eleven stored bits the tested payload decreases by
848473 hexadecimal digits. Adopting a shorter significand
requires its own numerical comparison.

## Page format

Use the same compact and key_of as
[the existing layout](scripts/late_direct_rate_layout.py).
There are separate fine and pooled arrays with 39512 and
15660 slots. Visit slots in increasing index and pack each
group of up to 64 slots into a natural, least significant bits
first. The high zeros of the final row need no padding in
the mathematical value. A reader still knows the number of
slots from the page index and bank.

An absent row contributes a zero bit. A present row contributes
a one followed by five bits for length and five for the first
survivor index. The verified support is contiguous. In general
verify the row against its exact nonnegative bound, including
all claimed missing coordinates, before using the page.

For b stored mantissa bits let the previous quantizer code
be 2^b e + m, with 0≤m<2^b. Store the ten-bit e literally at
the first entry. For each later entry use a k-bit token.
At the second entry predict the preceding e. Subsequently
predict 2e₁−e₂ where e₁ is the immediately preceding exponent
and e₂ the one before it. The order-one alternative instead
always predicts e₁. If e−prediction+offset belongs to
0..2^k−2, store that value. Otherwise store 2^k−1 followed
by the literal ten-bit e. After each exponent store m on b
bits. These e include the leading-one convention and carry
of the original code. They are not the shifts before rounding.

## Decoding invariant

A page suffix after a known number of slots is obtained by
right shifting by the number of consumed bits. At the start
of an entry keep the two previous decoded exponents in order.
The escape consumes the literal exponent. For another token,
prediction + token − offset recovers e as an integer, since
the two previous values were correct. If implementing on
naturals use e = 2e₁ + token − (e₂ + offset) for order two.
Do not truncate 2e₁−e₂ before the addition. The resulting
code has exactly the old quotient and remainder by 2^b.
This proves the invariant by induction through a row. A
second induction advances by the length field and the
presence bit over all slots. The omission of an empty slot
from the data never causes a change in the mathematical
row number. There is no numerical error from prediction.

Decode each page once to a batch of rows. Repeatedly scanning
a page for each scalar lookup can forfeit the space benefit
in checking time. Check decoded entries against the rates
as in the old bank. No proof of the encoder is needed if the
upper bound and missing slots are checked on the decoded data.
Selectors and their overhead remain to be built.

## Replay

    python3 -I -B docs/reduction/scripts/LateDeltaRates2752.py

The script used the cached compact deck after generate with
verify enabled. It decodes all 324155 values in each trial
and compares the full row dictionaries including empty slots
to the established quantizer. Of three choices per precision,
k=3, offset 4, order two gave the following results.

| b | hexadecimal digits | largest page, bits |
|---:|---:|---:|
| 11 | 1239546 | 26688 |
| 9 | 1077458 | 23040 |
| 7 | 915399 | 19392 |
| 5 | 753309 | 15744 |
| 4 | 672293 | 13920 |

SHA-256 of the fifteen output lines with LF is
`98bc82871fd57553d37c9089514dd4d763974152bb6e7052c5eb92c4c4d4a0b2`.
Each line includes the digest of the two banks in order,
one lower-case zero-padded hexadecimal page per line with LF.

For the review use the eleven-bit option at zero additional μG
relative to the old bank. At an assumed 20 μs extra per decoded
entry per pass over two passes budget 13 seconds. Allow 40000
bytes for the reader and indexing changes, leaving an estimated
808473 bytes saved against the original 2088019 payload.
This is an incremental model, excluding validation and the
rest of the late modules. It cannot be subtracted from a
manifest that does not contain those banks.
