# Compact prefix counts for FastRows

W19.43 replaces the count lookup within its used domain at
315d20a4c. It applies before both marked and unmarked evaluation.
Instead of padding all four axes to 17 and multiplying by the
product of four shift polynomials, pack the exact grid in
11-bit fields. Take prefixes with shifts that stay inside
each axis. No source credit for stored tables is assumed.

## Formula

Put n=cap b+1, r=radix b. The four actual pairs (n,r) are
(8,255), (7,255), (9,1445), (8,2025). Number points by
I(t)=∑_{j<4} t_j n^j for coordinates from zero to n−1.
For every alphabet entry with digit tuple t add one at bit
11 I(t). The initial histogram fits since r<2048. The digit
bound t_j<n follows from the existing alphabet checks.
Process axes j=0,1,2,3 in order. For each j take steps
h=1,2,4,8 in order, omitting h≥n.

Here is the step for transcription under Alias29.FastRows.

```lean
def prefixStep (n j h z : ℕ) : ℕ :=
  let w := 11 * n^j
  let full := (1 <<< (11*n^4)) - 1
  let reps := full / ((1 <<< (w*n)) - 1)
  let mask := reps * ((1 <<< (w*(n-h))) - 1)
  z + ((z &&& mask) <<< (w*h))
```

Use the resulting word z to read a positive count query
x,y,z',w by shifting right 11 I(x−1,y−1,z'−1,w−1) and
reducing modulo 2048. Return zero on any zero coordinate.
For a query with a coordinate above n fall back to the old
cnt. A general replacement at arbitrary indices without that
guard would require an additional argument.

## Invariant

At the start of step h on axis j each field at t counts
alphabet entries satisfying the following conditions.

* Coordinates before j are at most the corresponding t_i.
* At j the entry lies from max(0,t_j+1−h) through t_j.
* Later coordinates equal the corresponding t_i.

Initially this is the histogram because h=1. Since j<4,
w n divides 11 n^4. The quotient reps is the sum of powers
of two at offsets that are multiples of w n below 11 n^4,
by the finite geometric sum. Multiplying it by the low
w(n−h) ones leaves exactly the source fields with t_j<n−h.
Those blocks are disjoint. Shifting by w h advances only
coordinate j by h. In particular no field may wrap into
the next coordinate. The destination receives its old count
and, if t_j≥h, the count from t_j−h. The two intervals are
disjoint and form exactly the window of width 2h clipped at
zero. The total is at most r, so there is no carry. This
proves the next step. At the end of the axis the window is
at least n, establishing the prefix condition and initializing
the next axis with width one.

After the four axes, each field thus counts entries bounded
componentwise by t. This is precisely the original positive
cnt by the base-17 argument of ReaderMarkSparse2752. The
zero and fallback branches give equality everywhere. Transport
through the existing definitions by function extensionality.
The signed differences and every exponent query stay unchanged.

## Pilot and price

Run scripts/ReaderEvalGrid2752.py. The pilot independently forms
the old histogram and shift product and compares every positive
field. The ordered little-endian compact words, padded to a byte
boundary per grid, have SHA256
2640c2d56ab1138471ba83db1e684ce70560c5c519a70605ff50a9dbdac80347.

| Alphabet | Old bits | New bits |
|---|---:|---:|
| top | 1834563 | 45053 |
| second | 1730521 | 26408 |
| middle | 1973282 | 72171 |
| last | 1862307 | 45056 |

All 17154 positive-coordinate fields matched. Final integer
lengths total 7400673 versus 188688 bits. This is neither an
RSS measurement nor a source-size saving. Allow +13500 B for
code, proofs and integration, 0 μG and zero CPU credit pending
a queued pilot. Risk is high because division for mask creation
and kernel retention of intermediate words require measurement.
Share each mask across the fixed grid, and count this replacement
only once if combined with W19.36 or W19.38–41.
