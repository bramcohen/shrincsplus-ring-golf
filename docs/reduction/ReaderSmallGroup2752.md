# W19.55 Merge identical SmallReplay moment bases once for s = 0, 1, 2

Use the compact input from W19.54. For each nonzero field x set

    A = part x 0 + 2^256 * part x 1
    C = part x 2 + 2^256 * part x 3
    h = signed x

and emit ((A,C),h). By the sign split in term, value k m x equals
h times A^k times C^m over integers, including zero exponents. Decode
the compact words with the same fuel and termination test as scan.
By induction on fuel, summing the emitted terms gives scan, since
the zero word stops both and the successor consumes the same low
field. An internal zero field can be skipped since its h vanishes.
Concatenate all x,y rows using sum_append.

In Uniform2754.Small.Packed.Dense use the following interface, where
mergeTerms is the recursive merge below.

    abbrev Weighted := (ℕ × ℕ) × ℤ
    def moment (f : ℕ × ℕ → ℤ) (xs : List Weighted) : ℤ :=
      (xs.map fun t => t.2 * f t.1).sum

    theorem mergeTerms_moment (f : ℕ × ℕ → ℤ) (xs ys : List Weighted) :
        moment f (mergeTerms xs ys) = moment f xs + moment f ys

Return the other list if either is empty. For unequal head keys,
copy the lexicographically smaller head and recurse after dropping
it. For equal keys consume both heads and prefix their common key
with the sum of their signed weights, omitting that entry if the
sum vanishes. Induct on the sum of lengths. The one-head steps use
associativity and commutativity. The two-head step uses distributivity
(h+j)·f(a) = h·f(a)+j·f(a), including the omitted zero case.
This proof needs no sorting invariant. Recursively halving the input,
starting from empty and singleton leaves, now preserves every moment
by the lemma and sum_append. Sortedness matters only for efficiency.

Compute the merged table once per s via eval%, and kernel-check the
equality of that generated list to the recursive merge on actual
decoded data once. Use congruence and specialize f to the product of
powers for every replay check. Keep bounded, lift and recover. Never
repeat the sorting reduction inside the 45 moment proofs. Materialize
weights as integers without truncating them to the original field.

## Independent payload reconstruction

At 315d20a4c quick restricts coordinates outside the atom interval
to L−1 and requires the visit coordinate at L−1 if present. The
center runs use streak 0 j with j from zero through four. The free
runs at i from max(0,4−s) to three are visit, send and streak (i+1) j
for i < j ≤ 4. Dark contributes zero. Only streaks ending at four
are live at slot three. unitCost uses atom 1, so visit and send each
cost eight in free and each free streak halves its even copy count.
The boost in quick changes no coordinate selection. These rules give
all four 18-bit fields from prefix counts. The signed weight uses
W19.54's checked histogram identity.

Run python3 -I -B docs/reduction/scripts/ReaderSmallGroup2752.py.
It reconstructs the fields, checks their widths, compares recursive
merging to a dictionary and verifies both raw and grouped sums against
all 270 decoded SmallSeed targets. SHA256 over indexed nonzero codes
is afdfd42b194b64bde827286eb698f2e33ad90a6c5a30a65f9bcd9561dc8df355.
This checks the Python reconstruction against the moments. The
kernel bridge on actual data remains essential.

| s | Input | Keys | Surviving terms |
|---|---:|---:|---:|
| 0 | 961 | 325 | 325 |
| 1 | 1187 | 508 | 508 |
| 2 | 1187 | 694 | 690 |
| 3 | 1187 | 1079 | 1079 |
| 4 | 2338 | 2282 | 2282 |
| 5 | 1974 | 1943 | 1943 |

Limit the pilot to the first three tables. Their 3335 terms reduce
to 1523, saving 81540 moment visits across 45 checks. The other three
together save only 8775 visits. Reserve +14000 B incremental on W19.54
for definitions, proof, generation and checks. Model 0 μG and no CPU
credit until a paired run includes list generation, comparison, peak
memory, kernel time and printed axioms.
