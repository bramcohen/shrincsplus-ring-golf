# Compress the shared G9.8 magnitudes by base digits

Update the Eval and CachedRows row of SizeTrades2752 at f5ee41038.
Keep its sharing of 592 distinct magnitudes between 1050 uses,
its 90000 B adapter allowance and its printable encoding. Only
change the payload inside that encoding. The earlier gross
literal count of 1797779 B and the first 1192231 B saving are
already accounted for in S4.

## Local representation

Alias29FastRows uses base 2^136. Split the absolute integer at
each multiple of 136 bits from low to high and prefix its count
of digits in one byte. In the actual bank the maximum count is
82. Every digit fits in 124 bits. Use this last fact only for
the encoder check. The correctness argument requires digits
below 2^128. For a zero digit emit byte zero. For a positive
digit v select the minimal half-open byte interval [i,j)
containing all its nonzero bytes, numbered from the low end.
Then 0 ≤ i < j ≤ 16. Emit the byte

    t = 1 + j*(j−1)/2 + i

and j−i little-endian bytes for v shifted right by 8*i.

For a nonzero tag find the first j from 1 through 16 with
t ≤ j*(j+1)/2. The tag intervals at consecutive j are disjoint
and contiguous, since the preceding interval ends at j*(j−1)/2.
Their union is 1 through 136. Subtract 1+j*(j−1)/2 to recover
i. The read length is therefore exactly j−i. The bytes recover
the quotient by 2^(8*i) by base-256 expansion, and shifting back
recovers v since every omitted low byte is zero. The zero tag
consumes no following bytes.

Induct over the digit count with an arbitrary unconsumed suffix.
The first decoded digit is the low residue modulo 2^136. Apply
the induction hypothesis to the quotient and the same suffix,
shift its value by 136 and add. This yields the original integer
and leaves the suffix untouched. Iterating the result over keys
preserves their order and every word boundary. The argument does
not assume a carry property of the arithmetic that produced the
bank. It applies to the literals themselves. Retain each sign
and Int or Nat annotation at the use site and the original
kernel comparisons. Reify the decoded values once, with no
decoder recurrence in the proof terms.

## Reproduction and trade

Run scripts/ReaderAliasDigits2752.py from the repository root.
On the 62 modules at cae8a714ff the 24484 digits include 4234
zeros. I round-tripped all keys in sorted hexadecimal spelling
order, checking the final cursor. The payload before base85 was
205536 B. The printable output has 256920 B and SHA256
36dd0cc91be01b6ff45822603afa5af8c62b222e637cf9c73df26a90715b10f8.

W19.16 replaces the old 515548 B payload. Of 258628 B gross
incremental room reserve 28628 B for extra decoding, chunk
boundaries and integration, leaving 230000 B incremental.
Allow 30 CPU seconds for the extra digit processing, about
1.23 ms per digit, with no credit for reading fewer characters.
This is a planning allowance. Check elaboration and peak memory
on the combined sharing proposal. The unmodified shared stream
remains the option to buy back the extra time. W19.14 is disjoint.
