# W19.51 Packing the seven RootGuardCertTables columns

At 315d20a4c each c1 through c7 has the same first projection wt14.
The round-14 lexicographic words are (x,y,19−x−y) with x ≤ 9,
y ≤ 12 and x+y ≤ 19. The rectangle of 130 positions loses one
position for x = 8 and two for x = 9. This gives 127 words,
matching the 127 weights of sum 255. For each mask m and word t,
col m t is a sum of nonnegative weights multiplied by frequencies
bounded by 1+1+2. Thus every second component fits in ten bits
since 4·255 = 1020 < 1024. For the full mask the first summand
requires three strict increases, impossible at fixed digit sum.
The other two summands each have a false required coordinate.
Hence the seventh packed word is zero.

For column i store the literal Zᵢ = ∑ⱼ col mᵢ tⱼ · 1024ʲ.
The contribution from indices below j is at most 1024ʲ−1 by
the geometric sum. Shifting right by 10j discards it, and reduction
modulo 1024 removes all higher indices. The resulting list is
therefore obtained by the following shared definition.

    def unpackCol (z : Nat) : List (ℕ × ℕ) :=
      (wt14.zip (List.range 127)).map fun p => (p.1,(z >>> (10*p.2))%1024)

Define each cᵢ by applying unpackCol to its literal. Keep d1 through
d7 as direct kernel checks of the original data equality and retain
the loss and mean proofs. No additional packing theorem is required
in the delivered proof because the checks include unpacking.

Run python3 -I -B docs/reduction/scripts/ReaderRootColumns2752.py.
The pilot recomputes all seven columns from the weights and word
constraints and reconstructs all 889 pairs byte for byte after
unpacking. Proposed definitions hash to SHA256
5e8b5e14f721b861cd2c4ea855e08ccb6a60001e5b64c11798e548ff862a82c7.
The original definitions occupy 8645 B and the replacement 2186 B.
Reserve 3459 B for whitespace and other overlaps. Model −3000 B,
+5 CPU s allowing roughly 5 ms per field, 0 μG. Measure repeated
loss reductions, kernel time, peak memory, final bytes and printed
axioms before adoption.
