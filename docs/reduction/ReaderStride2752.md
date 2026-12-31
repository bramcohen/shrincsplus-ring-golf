# Product with separate strides for cells and splits

This is an optional refinement of ProductBatch2752 and
ProductBatchFuse2752 on bramcohen/astra-w20-census at 1ae4bcd6d.
Keep the original S11 cells, cap, support, shifts, metadata,
rounding and prices. Spend 0 μG. Use seven cells per first
convolution and eight splits per second accumulation. The
radix changes only inside the new checker.

## Lane transport

At 3390f1aff, use the CellCommon namespace and its open
declarations. The following interfaces suffice for converting
the small words to the original representation.

```lean
def stridePanel (v : ℕ → ℕ) (b n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, v i * (2^b)^i

theorem strideDigit (v : ℕ → ℕ) (b n i : ℕ)
    (hv : ∀ j < n, v j < 2^b) (hi : i < n) :
    stridePanel v b n / (2^b)^i % (2^b) = v i

theorem strideRound (v : ℕ → ℕ) (i : ℕ)
    (hv : ∀ j < 48, v j + 2^68 < 2^142) (hi : i < 48) :
    fieldAt 144 (stridePanel v 144 48) i ≤
      2^68 * ((stridePanel (fun j => v j + (2^68 - 1)) 142 48 /
        (2^142)^i % (2^142)) / 2^68)
```

For strideDigit write the sum as v 0 plus 2^b times the sum
for the tail by Finset.sum_range_succ' and pow_succ. At zero
take the remainder. At a successor divide first by 2^b. The low
summand vanishes since it is smaller than the divisor, leaving
the tail to which induction applies. This also works for b = 0.
Use the digit result with b = 144 after rewriting fieldAt by
shift and remainder, then b = 142 with the rounding
constant. Euclidean division of v i + (2^68 − 1) by 2^68
leaves a remainder at most 2^68 − 1, giving strideRound.

## First pass

Put R = 2^142 and use a cell stride of 64 digits. Require each
guard top below 2^74 and decreasing nonnegative lanes. For each
new panel check its unrounded scalar u satisfies u + 2^68 < R.
By the PB dominance argument all 48 lane sums are at most u,
so rounding gives a new decreasing panel with top below 2^74.
Do not infer the strict scalar check from a bit length of 142.

Use digits 0 through 3 for top, 4 through 51 for the 48 lanes,
and 52 through 63 for twelve repeats of the last lane. In the PB
convolution, digit 64t + 13 + r for 0 ≤ r ≤ 50 and cell t
uses only input digits 64t + r + i with 0 ≤ i ≤ 13. In
particular 50 + 13 = 63. Thus twelve repeats suffice and no
cell boundary is crossed. This argument needs the stronger shift
bounds in PB. Using just checkStepAt's i < 20 would be wrong.
Since each coefficient is below 2^74 · 2^59 = 2^133, including
the discarded overlaps, no carry occurs. Seven cells use at most
(7 · 64 + 13) · 142 = 65462 bits in the convolution. Keep
the 51 low outputs after the common shift and mask.

## Second pass

For each run of at most eight splits use a fresh stride of
55 digits. Gather by the original split-specific addresses.
Keep all PB Fuse merged weights and require
pay + 2^135 ∑ w < R² with the new R. Put the 51 outputs
in digits 0 through 50 and four copies of the contracted top in
51 through 54. The shift s ≤ 3 reads through 47 + 3 = 50
for the lanes and 51 + 3 = 54 for the top. Mask each slot to
positions 0 through 47 and 51. The unrounded formal top u is
below R² and dominates every panel sum. The panel alone is at
most (R² − 1)(R^48 − 1)/(R − 1) < R^50. Adding u R^51
still gives less than R^54. Consequently no slot carries into
its neighbor. The full quotient starting at 51 within the slot
is u. Check u + 2^68 < R before decoding the panel. Eight
slots need only 62480 bits.

Represent an original PairBank entry logically by its top and
the 144-bit packing of the same lane values with twenty high
repetitions. Use strideDigit on these values. All shifted reads
in shiftsAcc agree on the retained 48 positions since the largest
requested index is 47 + 3 + 13 = 63. Distribute the nonnegative
integer weights over the sum defining stridePanel. Induction on
shifts, edges and offers identifies the original accumulated
panel with stridePanel v 144 48 where v is the vector of formal
sums. No unproved equality of differently packed naturals is
used. Apply strideRound to each comparison in checkStepAt and
the same division argument to its top comparison. Keep PB's
support tests, rank inversion and guard arguments. The logical
144-bit bank need not be materialized in the evaluator.

There is no need to reprove positional decoding. In the same
revision `stridePanel v b n` is definitionally
`_root_.Alias29.Radix.encode (2^b) n v`. Apply
`Uniform2754.ChainCompact.read_field b n v hv i hi` and simplify
by the definition of fieldAt, Nat.shiftRight_eq_div_pow and
pow_mul. This gives exactly strideDigit.

## Reproduction

Use the PB Fuse script at 1ae4bcd6d, checked by digest in
the generator. From the repository root with that revision
available, and a fresh scratch destination, run

```sh
git show 1ae4bcd6d:docs/reduction/scripts/ProductBatch2752.py |
  python3 -I -B docs/reduction/scripts/ReaderStride2752.py > "$scratch/stride.py"
python3 -I -B "$scratch/stride.py" "$rows"
```

Here rows is the original 84-row WorkerThreeColumns output used
in PB. The cell batches have lengths 7,7,5 for width 16 and 7,7
for width 32. This avoids computing both shapes at block one.
All support checks, physical premises, metadata and rank proofs
outside the price replay remain obligations. In particular, a
65536-bit bound on a word does not bound total memory or time.
