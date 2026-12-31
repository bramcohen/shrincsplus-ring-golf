# Run codes for descending First scans

Start at 0f0858b95d3a9175b81cec3fddc1c2b2c979a03a and keep the
FirstBook2752 stream decoder. Compress its entire height word, including
runs crossing scan boundaries. The scan lengths still come from reach.
There are 41,665 hexadecimal digits in 42 words and 15,296 maximal runs
reading from the high end. Start the previous height at zero. Store
each run by its height increase d modulo 16 and positive length n.

| low bits as a number | bits consumed | d | n |
|---|---:|---:|---:|
| 0, 1, 2 modulo 4 | 2 | 1 | low two bits + 1 |
| 3 modulo 16 | 4 | 6 | 2 |
| 7 modulo 16 | 4 | 1 | 4 |
| 11 modulo 16 | 9 | 2 | bits 4 to 8 + 1 |
| 15 modulo 16 | 13 | bits 4 to 7 | bits 8 to 12 + 1 |

All lengths are at most 24 and no book has more than 401 runs.
Terminate with a single high one. Prepend each token by shifting the
remaining stream left by its width and adding the token. Each token
fits its width, so projecting low bits and shifting right exactly
invert this step. The high one ensures a final zero token is visible.

After r tokens, the accumulator equals the already read hexadecimal
prefix, the previous height is its last digit (zero for the empty
prefix), and the remaining stream encodes the untouched suffix.
For the next run put h = (previous + d) mod 16. Appending n copies
gives acc times 16^n plus h times (16^n - 1)/15 by geometric summation.
This preserves all three claims, even for a run of zeros. At the marker
the accumulated numeral equals the original argument to stream.
The encoded numerals use 14,811 hex digits. No fallback row is needed.

In Contacts.Wave.Cyclic retain the exact statement

```lean
theorem stream_book {q z u d : Nat} {xs : List (List Nat × List Nat)}
    (ok : good q z u d xs = true) : Book q z u d
```

Define unpackHeights : Nat → Nat by this bounded recursion with fuel
402. Materialize only the candidate Nat using eval%. For example the
load 45 statement is still
`theorem scans_ok : good 45 cap45 u d xs = true`.
All 42 original kernel checks remain. Even malformed input or insufficient
fuel cannot establish a Book without passing good. The generator also
checks equality of the recovered numeral before the original scan replay.

The combined hash for each family uses the generator order and the
filename, zero byte, source and zero byte for each member. Running
`python3 -I -B generators/FirstBook2752.py` reproduces these results.

```
InteriorFoldBook 17126 141875 34279 9aecba5fc8b24ecd530c9f800f9219fb269bb22bf358609a06f4ae1a08720f19
LargeFirstBook 24539 191903 27756 917ea6b08bc653586d94bd10e47c9608d15817b4ec461f751db78022f2873c8e
```

The shared reader is 1466 bytes, giving 63501 bytes total.
