# W19.59 Generate HeaderTickets from the tilt differences

At 315d20a4c in Alias29.Header.Price, keep the definitions of ticket,
tilt and computed. Move tilt and computed ahead of rates, since neither
depends on rates. Emit the two literal lists and the 63 individual
certificates using a shared command. Keep checks, low and high. Do
not define rates to unfold computed at every use.

Each tilt word consists of 49 little-endian base-512 digits, followed
by zeros. This covers indices 0 and 1 for the first two prices and
2+3h+e for the third price when h < 16 and e < 3, except index 49.
That final index has h=15 and e=2, so b=0. The price is zero for
q < 17 and avoid otherwise, independent of the tilt. The omitted
digit is also literally zero in every input word.

Start each word with predictor 500. For a digit x and previous value
p encode x−p+41 if −41 ≤ x−p ≤ 42. Otherwise emit 84 followed by
the quotient and remainder of x by 85. Set p to x. Use printable
ASCII 35+d except that digit 57 maps to 33. This avoids quotes and
backslashes. Inverting the offset or applying division with remainder
recovers the digit. Induction preserves the predictor and decoded
prefix. Pack by summing xⱼ·512ʲ for j < 49. Reject malformed streams
and check that exactly 63 words consume the entire input.

Generate 16 zero triples, the literal values of computed q for q
from 16 to 78, then avoid q u at u = 16,32,64 for 79 through 98.
The low and high proofs check both boundary ranges. At each middle
index emit the original decide +kernel proof of computed q =
rates.getD q []. The list lengths 16+63+20 give the original
out-of-range default. No correctness of the price generator is
trusted, and the source tilt words are preserved exactly.

Run python3 -I -B docs/reduction/scripts/ReaderHeaderRates2752.py.
This decodes the 3271-byte stream, recomputes every rate using
integer arithmetic from Alias29HeaderWeights and Alias29HeaderNumeric,
and reproduces both definitions and all 63 certificates byte for byte.
Those regions total 18829+4347 B with combined SHA256
1f05f2f320fc99f82878572d4cc2e811c1c54f0b278f66f88f585325395ee218.
Reserve 9905 B for commands, quoting and name and spacing overlap.
Model −10000 B and +10 CPU s allowing roughly 3 ms per price for
generation, 0 μG. Exclude dispatch, diagnostics and the numeric
definitions. Compare final bytes, generation, kernel time, peak
memory and printed axioms before adoption.
