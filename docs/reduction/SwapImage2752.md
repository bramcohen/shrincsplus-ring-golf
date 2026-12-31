# Signer image on int3

Keep the seven public statements in Alias29.U2752.Signer at
d567274d44. Take the overlay and payload from d94caa134 with
the matching stream and codec from fe02e3c46. The alphabet
dependency differs from the supplier. Use int3's literal alphabet.

```lean
theorem code_length : image.code.length = 7964
theorem data_length : image.data.length = 40960
theorem bytes : image.byteSize = 72816
theorem size_lt_limit : image.byteSize < MAX_PROGRAM_BYTES
theorem base_eq : dataBase image = 0xff6000
theorem layout_ok : LayoutValid layout size image
theorem valid : image.Valid size layout
```

Induct on the input list. Each cons contributes exactly n
entries from List.ofFn, so blocks w n xs has length xs.length * n.
The stream has 125 chunks. The first 124 give 64 words each
and the last gives 28. The payload has 160 blocks of 256 bytes.
Thus 4 * 7964 + 40960 = 72816. Substitute into the size bound
and data base definitions and decide. Apply layout_valid with
that bound and pair the results.

Separately, compare bytes before rebuilding all ten direct callers.
Decode the new short-copy stream and compare to the old 125
little-endian instruction literals. Re-encoding gives the same
stream. Independently form the payload integer by shifting the
lookup table, reversed path rows, first 616 ordered pairs,
five literal alphabet parts, sizes and degrees by their byte
offsets 0, 0x5300, 0x5400, 0x6000, 0x9c70 and 0x9d38.
Splitting at multiples of 2048 bits and extracting consecutive
bytes gives byte j at bit offset 8*j by division with remainder
by 256. Its little-endian expansion matches all 160 old blocks.
These are external comparisons. Length alone cannot prove equality.

| Bytes | SHA-256 |
|---:|---|
| 31856 | e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715 |
| 40960 | e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b |

## Isolated S08 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the SignImage2752 group.
The reference change is e9a856d60. Keep unrelated suppliers at
the parent revision. Probe the 7 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
