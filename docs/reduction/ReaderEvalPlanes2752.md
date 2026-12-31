# Four passes of differences on compact planes

W19.47 is incremental on W19.46. Retain its count guard,
26-bit fields, final decoding and signed traversal. Replace
only the construction of the biased rows. The aim is to form
each neighbor difference once per grid instead of reassembling
the eight neighbors at every row.

## Schedule

Write N=cap b+2, R=2^26, H=R/2 and L=312. For each fixed
x,y in range N pack the N² entries indexed by z,w, placing
bin j at field 12(Nz+w)+j. Each plane has L N² bits. Initially
use the twelve unsigned bins of W19.46. Let G be the plane
with H in every field. Let M_w have all bits set at positions
with w<N−1, zero otherwise. Similarly M_z selects z<N−1.
For one plane P the first two updates are

    P₁ = P + G − ((P >> L) AND M_w)
    P₂ = P₁ + (G AND M_z) − ((P₁ >> (L N)) AND M_z).

For the third update at x,y subtract the plane at x,y+1 from
the current plane plus G. For the fourth do the same at x+1,y.
An absent neighboring plane in these last two passes is G,
the representation of zero. Read the old layer before writing
the new one, or process each axis in increasing order.

## Proof

After j positive passes each field is H plus the signed
difference in the first j processed coordinates, in order
w,z,y,x. Each difference is the alternating sum of 2^j
unsigned input fields including outside zeros. Each side
has 2^(j−1) summands below 2^22. Thus the absolute value
is strictly less than H through j=4.

For the first pass the successor is unbiased and the zero
outside is represented by zero. Add H at every field before
subtracting. The w mask prevents a shift into the next row.
For the second pass, at an interior field the update gives
(H+a)+H−(H+b)=H+a−b. At a boundary field it gives H+a,
since both the shifted neighbor and the added bias are
masked out. The third and fourth passes give the same
calculation with a missing neighbor represented by H.
In particular adding a full G at the second pass while
zeroing the shifted boundary would give the wrong result.

For each step the per-field integer equality can be written
as the proposed new digit plus the subtrahend equals the
old digit plus the added bias. Multiply by R to the field
index and sum. All proposed new digits lie in [0,R), so
natural subtraction on whole planes produces exactly their
packing. This argument permits an intermediate carry in
P+G. Do not truncate the addition to the plane width before
subtracting. The final rows are exactly the biased words in
ReaderEvalScatter2752. Hence all subsequent equalities there
continue to apply.

## Pilot and price

Run the extended scripts/ReaderEvalScatter2752.py with the S
sizes.tsv manifest from ReaderEvalProjection2752. It compares
all 2970 whole rows from the planes with the compact neighbor
formula and all 27218 decoded fields with the direct signed
differences. The transcript SHA256 remains
9a64fa75958814c51712a721a42ebd4b28ff1309202707bd499f7e68b08b24bf.

For N=9,8,10,9 the four passes use 1304 plane updates over
the four grids. A plane has at most 31200 bits. This does
not include input construction, extraction or product costs.
Budget +6500 B incremental on W19.46, 0 μG and zero CPU
credit until measured. Risk is high because kernel reuse
of computed planes must be checked. Keep the original
compact row path if repeated plane reductions dominate.
