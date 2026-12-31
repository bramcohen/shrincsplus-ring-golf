# W19.71 Recover the two FastPairs input tables from guard

At cae8a714ff the literals in Alias29ContactsReplay are both determined
by Alias29.Alphabet.guard. Import the alphabet directly and generate
the two Nat literals at elaboration time. Keep the shifts, reductions
and checks in the consumers unchanged.

Take each of the 255 little-endian 16-bit fields of guard. Decode the
two low nibbles x,y and the high byte z. Check x ≤ 11, y ≤ 13 and
x+y+z = 22. Count the triples in a 12 by 14 by 23 array H, so that
the sum of H is 255, including multiplicities.

For multiplicity, traverse x then y in increasing order with x
outermost. Keep x+y ≤ 22 and emit H(x,y,22−x−y), including zero
counts. In the full rectangle the excluded indices 14x+y are
153, 166 and 167. In the retained enumeration, positions below
153 have their own index and the remaining positions through
164 have index i+1. Thus the order agrees with code in FastPairs.
The last retained pair is (11,11).

For rect, copy H. Sweep the three axes successively, traversing
each line from coordinate one upwards and adding the immediately
preceding entry to the current entry. After a set of initial axes
has been processed, the entry at p counts fields whose coordinates
are at most p on processed axes and equal to p elsewhere. This is
true initially by definition. Along the next line the running total
adds disjoint classes with a fixed coordinate, establishing the
invariant by induction. Hence after the three sweeps each cell is
the inclusive rectangle count. All intermediate values are at most
255. Pack one byte per cell with index 322x+23y+z, which is exactly
the original rect shift divided by eight. A right shift and remainder
recover the desired byte because each field fits.

Run python3 -I -B docs/reduction/scripts/ReaderGuardTables2752.py.
The pilot performs 10826 additions and reproduces both original
literals exactly. SHA256 of their lowercase hex representations
separated by newline is
9cc6c1448f6ece12deae4597ba982dba13bdb7f75cfe5534f0043a591efe81bf.
Of 8061 B reserve 5061 B for generation, import and SS13 overlap.
Model −3000 B, +2 CPU s allowing about 180 μs per update and 0 μG.
Count no bytes of guard itself or the W19.70 histogram outputs.
If W19.69 is applied, read its emitted guard literal. Measure
combined bytes, import cost, kernel time, memory and axiom prints
before adoption.
