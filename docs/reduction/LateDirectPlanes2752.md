# Bit and byte planes for the late direct tables

RS-08 covers `LateDirectTables`, `LateDirectLevelData` and
`LateDirectAtomBank`. The `LateDirectFrames` family stays with RS-06.
Each rewritten expression produces the same natural number as its
original hexadecimal literal. The lookup tree, the table field widths
and the downstream comparisons stay as specified in the source.

## Representation and inverse

For a natural number `N` in a packed table page of cell width `w`,
take `c = ceil(bitLength(N)/w)` and set
`x_i = (N >>> (w*i)) mod 2^w` for `0 ≤ i < c`. Reconstruction is
`N = sum_i x_i * 2^(w*i)`. The candidates are the original cells,
successive differences modulo `2^w`, and XOR with the preceding cell.
The predecessor of the first cell is zero. For differences the inverse
is addition of the previously recovered cell modulo `2^w`. For XOR
the inverse is XOR with that cell. Applying each identity from left to
right recovers every original cell by induction. No truncation of high
bits occurs because each input cell is below `2^w`.

A byte plane lists the same byte of all cells consecutively, beginning
with each cell's least significant byte. It pads the most significant
plane with zero bits up to a whole byte. Its length is
`c * ceil(w/8)`. A bit plane lists the same bit of all cells
consecutively. Pack each group of up to eight bits into a byte, in
increasing bit order, padding the last byte of each plane with zeros.
Its length is `w * ceil(c/8)`. These are index permutations on the
meaningful bits. For byte planes the read index for cell `i` and byte
`b` is `b*c+i`. For bit planes the byte index for cell `i` and bit
`b` is `b*ceil(c/8)+i/8` with bit offset `i mod 8`. Their inverses
read only meaningful cells. Compress the byte list with the same bounded
short LZ and Base85 encoder used in SizeRecode2752. Decode with the
expected byte length and then apply the appropriate inverse.

Widths are taken from the actual table readers. The detail and pool
heads use 28 bits and their bodies use 21 bits. Terminal levels use
15-bit offsets and 23-bit values. An atom body contains 180-bit cells.
All changed literals have at most 256 cells and none exceed 180 bits
per cell. Zero and other small literals can use the existing source
representation. The encoder compares complete replacement terms with
the R3 Base85 baseline, and can also choose a shorter untransposed LZ
term. The candidate is discarded unless an independent inverse
reconstructs the original natural number, including the top cell.

Lean materializes the checked data expressions using the existing
`eval%` route; its output must be checked by the kernel at the original
certificate consumers. The source-stage data transform is distinct
from build-time and kernel verification. Generated table files stay
in the staging tree.

## Pilot measurement

The input was `g6m42/cert-asm` at `941a44709`, with no change in these
files through `7223f509a`. R3 conversion uses `3bcb09729` and the LZ
codec uses `dacfe4c54fb`. The column sizes include emitted replacement
terms and the added imports but exclude shared decoder code.

| Module | Old R3 B | Candidate R3 B | Difference B |
|---|---:|---:|---:|
| LateDirectTables | 652,571 | 501,726 | 150,845 |
| LateDirectLevelData | 75,515 | 60,502 | 15,013 |
| LateDirectAtomBank | 50,634 | 18,953 | 31,681 |
| Total | 778,720 | 581,181 | 197,539 |

On the same three files, the untransposed LZ baseline removed 74,109 B.
Both numbers are intermediate byte differences. The venue delta must
include the decoder and any effect of R4, R1 and R2. The comparison is
orthogonal to replacing the Frames encoding, and would overlap any cut
that removes the same retained tables from the certificate closure.

## Reproduction

Run `python3 -IB docs/reduction/scripts/late_direct_planes_2752.py` to
check the 540 inverse examples. To produce the three-file overlay,
supply a source directory, a new output directory, the
`docs/reduction/scripts` directory from `dacfe4c54fb`, and the packer
checkout at `3bcb09729`. Copy the overlay and the updated
`ImageStreamCodec2752.lean` into a scratch copy of the source. Compare
pack2752.py in S2 venue mode on the two source directories, using
`Uniform2752CertificateReduced` and `certificate_reduced` as roots.
