# HT3 frame reads at the historical request

Fix a loaded signer state r and StaticCopy r v. For every 1 ≤ j < 824 define
RequestFields v j by these identities, with addr and the functions on the right from HT3.Frames.

* TopSeek.word v (addr j) 12 = ((w (modulus j)).truncate 32).zeroExtend 64
* TopSeek.word v (addr j) 20 = addr (j/2)
* v.getMem (addr j + 32) = header j (origin j) (level j)
* For 412 ≤ j, TopSeek.word v (addr j) 40 = w (0x80000 + 72 * leafNo j).

Take the initialized heap state from Loaded.trace and Stored.snapshot.init.
From this state to the first seek, the frame region is retained except for the
start/end word at row 512 and the cursor at row 256. For each of offsets 8,
16, 32 and 40 the address has residue that offset modulo 64. This excludes
both exceptions. Apply Heap.readback and TopSeek.word_eq_getWord32. The
parent address is below 0x9ee00 and the triple address below 0x92000, so
truncation and zero extension leave each unchanged. Only the lower half
of offset 40 is required.

From the first seek to v use StaticCopy.fields with offsets 12, 20, 40 via
readAt and injectivity of toNat. For the full header use mem_of_halves at
32 and 36. This proves RequestFields independently of how often the cursor
or the lists have changed.

For 2 ≤ j < 824 with v.x4 = frame j, the physical TopHash.parent v is
therefore addr (j/2). The physical TopHash.modulus v is the load at offset
12 of that parent. Since 1 ≤ j/2 < 412, modulus_ok identifies this load with
divisor (modulus (j/2)). This also covers a child of the root. Comparing
with the divisor at the issued request identifies the numerical modulus
using the two Fits bounds. The request header and, at a tip, the triple
pointer follow from the same fields.
