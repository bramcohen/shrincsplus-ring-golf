# Delta-packing S1b streams

RS-10 tests whether the bytes supplied to the existing Lean decoder
can be made smaller by prediction before LZ encoding. The baseline
is RT-01, `e14a14b9617168f9055f850be9b8a6d0be7b5c2f`. This is
a payload experiment and does not change the proof or the packer.

## Approach and estimate

`Uniform2752S1bCheck.decodeDateAux` already represents each price
row using the previous row as a base, with increments in the
16-bit ring within the row. Its 46-step decoder reads either a
one-bit zero or a signed difference with a variable bit width.
`readFront` also varies the field width. The load modules use
`eval%` to compute prices from the supplied streams and derive
donor words from those prices. These functions consume the
supplied data. They do not determine the source prices from the
load number. A full regeneration would require an independent
source for these choices.

Test byte prediction across fields and within them. Use zero
estimated saving for the full pack until a candidate beats the
ordinary stream including the cost of its inverse and is integrated.

## Worked argument

For a stride d, preserve the first d bytes. Replace each later byte
x[i] by x[i] − x[i−d] modulo 256. Adding back the previously
restored byte in increasing index order recovers the original
by induction on i. When d divides the length, also test storing
the array in d consecutive columns. Column j consists of the
bytes at offsets j, j+d, … . Inverting this permutation before
the prefix sums recovers the same byte sequence and lengths.

Use strides 1, 2, 4, 8 and the declared field width for uniform
streams. For mixed-width miscellaneous data use only the fixed
strides. Compare differencing, transposition and their composition.
Select the candidate with shortest zlib level-6 representation,
breaking ties by stride then flags. This ranks candidates cheaply.
The actual measurements below use the ordinary ImageStreamCodec2752
format with the RS-06 bounded match search and Base85. Check the
inverse on every candidate before ranking, then check the inverse
again after decoding the winning payload. A negative result only
covers this search.

## Replay

Run `python3 -IB docs/reduction/scripts/size_s1b_delta_2752.py` with
the source pin available to Git. Each row gives the stream family,
number of streams, original bytes, ordinary bytes after keeping the
better of the original and the RS-06 ordinary encoding, best bytes
after also allowing the predicted candidate, and the number of
strict improvements over ordinary. All sizes count the ASCII
contents of the Lean string literals, without delimiters.

## Measured result

| Family | Streams | Original and ordinary B | Best B | Improved |
|---|---:|---:|---:|---:|
| Front | 17 | 241,201 | 241,201 | 0 |
| Miscellaneous | 51 | 838,291 | 836,081 | 23 |
| Prices | 51 | 536,628 | 527,073 | 34 |
| Splits | 17 | 499,313 | 495,383 | 13 |
| Total | 136 | 2,115,433 | 2,099,738 | 70 |

The measured gross reduction is **15,695 B** before specifying which
transform each stream uses, its inverse and the proof integration.
The ordinary encoder alone never beat the supplied stream.
The comparison excludes RS-06's alternative short-distance decoder.
It would be incorrect to add the two savings. No additional packed
credit is warranted. Regenerating the source choices remains open.
