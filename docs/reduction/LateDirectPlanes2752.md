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

## Paired venue source measurement

Both packs use `tools/pack2752.py` at `3bcb09729` in S2 venue mode
and the certificate source at `7223f509a`. The trial overlays the
three generated files and the shared codec at `18b17dd76`.
The final generator's emitted terms are slightly shorter than the
pilot terms. It saved 198,329 B at R3 over the three local modules,
before shared decoder overhead and whole-package pruning.

| Stage | Baseline B | Trial B | Saved B |
|---|---:|---:|---:|
| Raw source | 77,212,990 | 76,607,528 | 605,462 |
| R4 declaration shake | 66,984,275 | 66,378,813 | 605,462 |
| R3 literal packing | 64,706,877 | 64,508,548 | 198,329 |
| R1 syntax | 56,640,755 | 56,437,904 | 202,851 |
| S2 venue output | 54,093,672 | 53,890,549 | 203,123 |

Summing the regular file lengths independently reproduces the
last row. Each output has 680 regular files, 681 venue entries,
and largest file size 2,095,740 B. The trial contains 790
`decodePlanes` text occurrences and is 20,336,117 B above the
venue total cap. Package fingerprints:

* Baseline `77f999e73014f22530d7f140e109e5b237a8aa9973993fca0ddf652757e7ed34`
* Trial `77bafc1cfc4efc2c74bff94c7b364c1f3cb78572299f2f966d017d695e7b76ab`

The generated overlays can be reproduced and checked against these
SHA-256 digests:

| File | SHA-256 |
|---|---|
| LateDirectTables.lean | `36a9bb6839f264be8266a973b3250d78d2b1d7fc0fc603695416d9cbc447e45b` |
| LateDirectLevelData.lean | `0b14ed1a113d69419ca20a50ef3772ef9ee8d9cf43a165928eaa6b0f427b6da3` |
| LateDirectAtomBank.lean | `5ae6a2266dd797af094a059f02208242e3bf539376609aab403afe76e0485f7b` |

This is a source packaging measurement. Kernel validation, source
admission and the build limits are separate pending checks. The
focused replay manifest check and the 540 round trips passed.
