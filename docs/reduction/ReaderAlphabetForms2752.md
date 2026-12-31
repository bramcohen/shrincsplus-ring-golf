# W19.69 Generate the five Alias29Alphabet words by multiplicity

At 5f12e83796 traverse the admissible digits in lexicographic order,
starting with the least significant digit. For each of the first four
words, take a,b,c from 0 through the cap, with a outermost. Set
d = sum − a − b − c and retain precisely 0 ≤ d ≤ cap. In natural
arithmetic check a+b+c ≤ sum before subtracting. Emit the key
a + 16b + 256c + 4096d. These are exactly the valid keys since the
first three digits determine the last. For guard take a from 0 to 11
and b from 0 to 13 with a+b ≤ 22. Its key is a + 16b + 256(22−a−b).
Here the last quantity in parentheses occupies a byte. Restricting it
to a nibble would lose admissible keys, including a=b=0.

| Word | Cap | Sum | Keys | Nonzero counts | Max count | Fields |
|---|---:|---:|---:|---:|---:|---:|
| top | 7 | 8 | 161 | 134 | 4 | 255 |
| second | 6 | 9 | 180 | 180 | 2 | 255 |
| middle | 8 | 12 | 375 | 375 | 4 | 1445 |
| last | 7 | 12 | 315 | 315 | 7 | 2025 |
| guard | 11,13 | 22 | 165 | 122 | 4 | 255 |

Pack the count for key j at bit offset 3j, including zero counts.
Decode by repeatedly extracting the low three bits and shifting by
three. For a key with count r and current output length i, append
r copies at offsets 16i through 16(i+r−1) in steps of 16. The
invariant after processing j keys is that the output consists
of the first j runs in order and the remaining count word is
the original divided by 8^j. This holds initially and is preserved
by division with remainder since r < 8 and each key fits 16 bits.
The original sequence order matters. Equality of multiplicities
alone would permit a permutation. The pilot checks the full rebuilt
literal and nominal length, including the high field whose leading
zero digits are omitted by hexadecimal formatting.

Run python3 -I -B docs/reduction/scripts/ReaderAlphabetForms2752.py.
All five literals round-trip. SHA256 of the five count words in
table order, lowercase Python hex followed by newline, is
38d2b4bf159266e5aa3295022c864f347136aacc68234e8dec232339a846a8b8.
Use a command emitting ordinary Nat literals with unchanged names.
Keep all validity decisions, total and axiom prints. Apply after
canonical source-based generation, including the signer data pilot
in W19.68, or consume the elaborated constants in that generator.

The five literals shrink from 16940 to 909 B. Reserve 6031 B for
generation, imports and invocations. Model −10000 B, +3 CPU s at
about 0.7 ms per output field and 0 μG. Price these source literals
only once. W19.68 changes a separate copy in SignImage2752. Verify
combined bytes, elaboration, kernel time, memory, image hashes and
printed axioms before adoption.
