# Fixed-width lines and counts in Low child certificates

Use the twelve part files at 93328f60f4733ba5ebf99058820a1bad95ffc712.
The count lists alone cost about 2509 bytes, so sharing their directory
cannot save 10934 bytes. Instead encode each count together with its
line. All 650 scales equal one. For intercept a, slope b and count c
the observed ranges are

| field | minimum | maximum |
|---|---:|---:|
| a | 18449713837374431293 | 19907898564008186744 |
| b | 43847148177 | 11168301180384 |
| c | 1 | 1531 |

Thus 0 ≤ a − 2^64 < 2^61, b < 2^44 and c < 2^11. Make the digit
(a − 2^64) + b 2^61 + c 2^105 in radix 2^116. Keep each of the 23
lists separate in least-significant-first order with an explicit
length. After division by 2^(116i), all preceding digits vanish.
Taking the low 61 bits and adding 2^64 recovers the intercept.
The next 44 bits recover b and the following 11 recover c. This gives
the same ordered list of (Line, Nat) pairs, including the last count.

Use `LowReplay.readLines : Nat → Nat → List (Line × Nat)`.
The first projection supplies the old line list. The two projections
together supply the original arguments to LowReplay.rows with both
cursors zero. Induct on the remaining list, preserving the endpoint
and line index. Equal lines and counts give the same consecutive
endpoints, amounts by the same ceiling division, and equal successor
cursors. Hence all 58,287 triples agree. Check each independently
against the original tables from 7eb47ddebe0ef098ff0499388ae765d7e6012c25.

All original check statements remain. In particular in Low2752T2
the last linear node keeps

```lean
theorem ok8 : c8.check zn 2 = true
theorem ln8 : c8.checkLines zn = true
theorem rw8 : c8.checkRows = true
theorem all8 : c8.OK zn 2
```

Only the input representation changes. The three root modules and
the equalities relating their child shapes to the trees stay intact.

The twelve parts and shared module occupy 71109 bytes, a reduction
of 12825 from 93328f60f. The SHA256 of the output of
`python3 -I -B docs/reduction/scripts/LowTripleReplay2752.py` is
`faa4975535742e0db5d1806aabfcd307290a622bdcc5aba6574cced7a120ed9c`.
The script verifies the generated sources against the checked-in files
by default. Use --write to regenerate them from the pinned original.
