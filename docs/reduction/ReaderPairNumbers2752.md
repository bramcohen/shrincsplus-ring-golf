# W19.62 Generate PairNumbers from the pair blocks

At 315d20a4c move only the 36 natural definitions v00 through v77
(lower triangle) from PairBatch0 through PairBatch5 into an early
data module imported by PairNumbers and the batches. Keep their
names and namespace. If using W19.15 put the sparse expansion there
as well. The naturals require no block proofs. Do not import the
batch proofs in PairNumbers, since the block development already
uses the columns. The generation step belongs before positive in
PairNumbers. Use literal output so the kernel never recomputes the
generator at each reference.

For 0 ≤ j ≤ i < 8 let vᵢⱼ be the packed word, εᵢ the sign given
by the parity of the number of set bits in i, and B = 2^28. For k
from 0 through 1020 form the signed integer

    cₖ = ∑ᵢ ∑ⱼ≤ᵢ (if i=j then 1 else 2) εᵢ εⱼ ((vᵢⱼ / B^k) % B).

All words lie below B^1021. By ordinary digit expansion, multiplying
by B^k and summing in k gives totalInt known. Indeed each off-diagonal
word occurs twice with the same sign by symmetry in PairFinish, and
each diagonal occurs once. This argument distributes over integer
addition. Extract digits before signing, since extracting after signed
addition would propagate borrows and change the columns.

For each nonzero cₖ emit (|cₖ|,k) in the positive or negative list
according to its sign, in increasing k. The difference of the packed
columns is exactly the preceding sum. For each n from 0 through 27
compute the difference of hitsPow on these lists using k^0 = 1 even
at k = 0. Check nonnegativity before emitting the corresponding
secondNum arm, retaining the zero default. Keep numeric, the existing
bounds, PairFinish.arithmetic and complete and every block check.
The generator adds no hypothesis to the histogram proof.

Run python3 -I -B docs/reduction/scripts/ReaderPairNumbers2752.py.
All 443 positive entries, 313 negative entries and 28 moments agree
byte for byte. The three definitions cover 11734 B with SHA256
0e93453d5a4f28104f4df3e3ad5085048e72496795a1c70f2946c425a8bac7bb.
Reserve 6734 B for the generator, imports, spacing and name overlap.
Model −5000 B, +4 CPU s allowing about 68 μs per extracted digit or
moment term, 0 μG. Count no bytes from the moved words, which remain
in W19.15. Check import closure, generated sizes, batch timings, peak
memory and printed axioms before adoption.
