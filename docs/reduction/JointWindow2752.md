# Exact rate interval for first-date rows

In Uniform2752InteriorBandFirstTerms put

```lean
def WindowOK (rows : List (Nat × List Nat)) (F : Front) (cap n : Nat) : Prop :=
  ∀ r, F.rate n cap ≤ r → r ≤ F.rate 0 cap →
    ∃ v xs, upper rows r = some (v :: xs) ∧ xs.length ≤ 6

theorem success_iff {rows : List (Nat × List Nat)} {F : Front}
    {cap k n : Nat} (hk : k ≤ n+1) :
    (∃ table, firstTerms rows F cap k n = some table) ↔ WindowOK rows F cap n
```

Both terms in the maximum are nonincreasing in the entering count and fall
by at most one per step. So is the maximum. By induction on n every integer
between the endpoints is attained. If a rate is below the previous minimum
then it equals the new minimum. Apply first_bound at a witness for necessity.
For sufficiency, each lookup at c ≤ n succeeds by the two endpoint inequalities,
and wmix accepts the indicated length. Induct on a list to sequence successful
Option values. Apply this to the prefix of length k and, if k ≤ n, the suffix
starting at k of length n+1-k. Folding either shape of suffix always succeeds.
The hypothesis matters because a longer prefix can query rates below the interval.

Generate exactly one key per integer in the interval, mapping r to
upperRef q r first triple K. Lookup returns that value by induction on keys
using the witness r minus the minimum. Triple rows have length three.
For ordinary rows min first 2 indexes the outer map of length three,
and the inner map has length seven. Neither length needs evaluating HRef.

In Bands.Dated use a Menu with fields front, cap, first, triple and K.
Let m be a menu per flag and sieveTable q b m the successful firstTerms value
(default empty). Fill each flag's mix by this table for its label at block b.

```lean
theorem fillRows (q : ℕ) (c : Case) (a : Data) (m : ℕ → Menu) :
    Rows c (fill q c a m) (fun f => sieveTable q (c.2.2/4) (m f))
```

The three block regimes have (k,n) equal to (29,28), (7,18), (4,12).
Invert list map membership and apply success_iff. This proves mix shape
for every menu. Correctness of physical prices and the final budget require
additional arguments.
