# Grow both reverse stripes together

W21.78 replaces the reverse-word construction in W21.69 at
f529a5c0e. Keep the FullLow digit extraction, parity products,
final padding and all other checks. In the notation of
ReaderParityDot2752 use the following statements.

~~~lean
def revWord (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  packRow n (fun j => T (n-j) * 12321^j * 10000^(n-j))

def revPair (T : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (T 0, 0)
  | n+1 =>
    let z := revPair T n
    (((12321*z.2) <<< 1536) + T (n+1)*10000^(n+1), 12321*z.1)

theorem revPair_eq (T : ℕ → ℕ) (n : ℕ) (hn : n ≤ 28)
    (ht : ∀ i ≤ n, T i < 2^360) :
    revPair T n = (stripe 0 (revWord T n), stripe 1 (revWord T n))
~~~

Put R=2^768. At index j≤n the digit is less than
2^(360+14n) ≤ 2^752 by ht. Thus stripe p is exactly the
sum of digits at j=2i+p times (R²)^i by W21.69. For n=0
only the first digit is present. In passing from n to n+1
the new digit at 0 is T(n+1)·10000^(n+1). At j+1 the new
digit is 12321 times the old digit at j. Old even positions
therefore become odd at the same exponent of R². Old odd
positions become even one exponent higher. Distributing
12321 across the two sums and using the shift identity
gives precisely the successor equation. Restrict ht and hn
for the induction hypothesis. This also shows the combined
word satisfies V(n+1)=12321·R·V(n)+T(n+1)·10000^(n+1).

Run one forward scan per block with T the next continuation.
Retain each emitted pair for all k+m=n. Carry 10000^n as a
third component, starting at one and multiplying by 10000
at each step. This avoids recomputing any earlier pair by
recursion. Test the T bound once on each input row. If it
fails use the original direct sums.

## Arithmetic and price

~~~sh
python3 -I -B docs/reduction/scripts/ReaderParityDot2752.py <docs/reduction/scripts/ReaderSelector2752.py |
  python3 -I -B docs/reduction/scripts/ReaderReverse2752.py > "$scratch/reverse.py"
python3 -I -B "$scratch/reverse.py"
~~~

Generated digest
3dfc30b8f5d002a0aaf17d4083832617e1e60a9984a4ffa62ff5c48583b4400f.
All 5336 combined prefixes and pairs in 279 streams matched.
The largest word had 21335 bits. The 51232 product checks
and W21.67 bill digest remain unchanged.

Replace the W21.69 charge for 57405 entries at 300 microseconds
each by 5336 steps at 900 microseconds each. This gives
12.4191 CPU seconds gross. Allow 2.4191 s for validation
and access, giving −10 CPU seconds at +6000 B and zero μG.
Use only if the reverse vectors are actually materialized
once rather than recomputed in later kernel checks. No
change to the assumed price of parity products.
