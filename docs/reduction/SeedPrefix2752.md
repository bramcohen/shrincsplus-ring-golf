# Rebuild the six seed rows without importing the planes

At 07cc29e1e implement ReaderSeedForms2752 at 1ba602fb7 in
Uniform2754.Small.Packed.Series. Use Alias29Alphabet and
Mathlib.Tactic.Eval directly. Keep Uniform2754SmallBank. Importing
the plane checker here would cycle through SmallProfile.

```lean
private def seedRows (s L words count : Nat) : List Nat
private def table0 : List Nat := eval% (seedRows 0 9 Alias29.Alphabet.top 255)
def data : ℕ → ℕ → ℕ
 | 0, 0 => eval% (table0.getD 0 0)
 -- repeat for all six tables, nine rows each
 | _, _ => 0
```

Use second, second, second, middle and last for the remaining tables
with (L,count) equal to (8,255) three times, (10,1445) and (9,2025).
Keep low, lookup, checks and theorem split unchanged. In Dense.S0
through Dense.S5 keep the respective statements

```lean
theorem passed (k : ℕ) (hk : k ≤ 8) : replay 0 9 data k = true
```

with the local plane data, table number and L substituted in each.

## Two in-place transforms

Encode p by four little-endian base L digits. Put N = L^4.
Accumulate the alphabet's four nibbles, each incremented by one,
at this index. Every incremented nibble is below L. Along axis j,
stride e = L^j, visit p in increasing order. When its digit is
positive add the count at p−e. Induction up a line gives its
inclusive prefix. After four axes the array A counts words strictly
below each unshifted threshold, since d+1 ≤ t iff d < t.

Copy to signed integers. Along each axis, again in increasing order,
subtract the entry at p+e except at the last digit, where the
outside count is zero. The next entry is still untouched on this
line. One word contributes −1 at its digit and +1 at the last
coordinate on each axis. Four differences give sign (−1)^b for b
last coordinates since 4−b and b have equal parity. Thus the final
weight is the signed sum with all border terms retained.

## Computing a moment

To restrict p to [l,r) and replace other digits by L−1, use

    N−1 − (((N−1−p) / L^l) % L^(r−l)) * L^l.

Subtraction from N−1 complements each digit without borrowing,
so the selected digits are restored. Let Q(l,r,f) be A there,
except return zero if f < 4 and digit f of p is below L−1.
Put B(l,r) = Q(l,r,r) times 2^l if r=4 and times 2^(3+l−r)
otherwise. With R = 2^256 use

    X = sum_{j<4} B(0,j) + R B(0,4)
    Y = sum_{4−s ≤ i < 4} (8(Q(0,0,i)+Q(i,i+1,4))
        + sum_{i<j<4} floor(B(i+1,j)/2) + R floor(B(i+1,4)/2)).

The lower limit saturates at zero. Starting from each nonzero signed
weight w, multiply by X after each k and multiply an inner copy by Y
after each m. By induction the addend at 9k+m is w X^k Y^m.
Visit exactly k+m ≤ 8. The replay below checks every resulting sum
is nonnegative, has no digits above k+m in radix R and uses fewer
than 193 bits per digit. Place digit i at bit 192(9m+i) in row k.
These fields cannot overlap because i ≤ 8. This proves the base
projection recovers every digit. The existing replay kernel tests
remain independent of this calculation.

Run `python3 -I -B docs/reduction/scripts/SeedPrefix2752.py` with
07cc29e1e available. The six support sizes are 961, 1187, 1187,
1187, 2338 and 1974. All 54 words agree including zero padding.
SHA256 over lines of table index, row index and lowercase hex is
`09e5eae11605e3ad878dc0a1f0e056f8c5d122d00f399bdef20c3395a2b48f99`.
Reprice W19.76 against 24,655 projected bytes. Timing is open.
