# W19.68 Rebuild the shared signer data from existing inputs

In SignImage2752 at 5f12e83796 leave code and both blocks functions
alone. Generate the literal argument list of blocks 8 256 for payload
from the five existing Alias29Alphabet words, the lookup formula and
eight exceptional blocks. Apply in the final submission copy after
canonical generation. Use the alphabet module directly, which imports
Std.Tactic. Avoid importing the image assembly to obtain the lookup
formula. Keep the existing sharing of payload in SignLogCode2752.

Initialize 40960 zero bytes. For 0 ≤ i < 5265 put the four little-
endian bytes of 128·(i % 39) + 79872·(i / 39) at 4i. The quotient
is at most 134 and the remainder at most 38, so these words fit
32 bits. Starting at offset 24576 append the following fixed-width
little-endian words from Alias29.Alphabet.

| Name | Bytes | Start |
|---|---:|---:|
| top | 510 | 24576 |
| second | 510 | 25086 |
| middle | 2890 | 25596 |
| last | 4050 | 28486 |
| guard | 510 | 32536 |

Copy original blocks 83 through 88 and 156 through 157 at their
zero-based positions. The first interval is [21248,22784), between
the end of the lookup table at 21060 and the start of the alphabet.
The second is [39936,40448), after the alphabet ends at 33046.
Thus these writes are disjoint. In particular the partial blocks
at the ends of the two generated regions retain their zero padding.

For each block index i < 160 emit the natural obtained by summing
byte 256i+j times 256^j for j < 256. The lower j digits sum to less
than 256^j. Shifting right by 8j discards just these digits, and
BitVec.ofNat 8 removes the higher ones. This proves the unchanged
blocks function reads back the specified bytes. Emit ordinary Nat
literals so no lookup computation is added to the machine or its
kernel reductions. Keep the existing length and image proofs.

Run python3 -I -B docs/reduction/scripts/ReaderSignerData2752.py.
It verifies every one of the 160 block naturals against the original
and checks the 40960-byte SHA256 against the module header,
e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b.
After W23's leading zero trim, 62335 hex digits remain. The eight
exceptions use 3424. Reserve 8911 B for generation, import and
integration. Model −50000 B, +5 CPU s at about 120 μs per byte,
0 μG. Count the payload only once and exclude all signer code
and alphabet source bytes. Reprice if the five alphabet constants
are unavailable. Check combined import closure, final source,
elaboration, kernel time, peak memory and axiom prints before adoption.
