# Audit of grouped Product terms with an isolated top

I checked ProductBatchFuse2752 at 1ae4bcd6d4d188600f211ec576c11dc47422b052
against ProductBatch2752 including the timing correction. The second
summation is valid under the first contraction invariant. Retain the
stronger scalar check and the full quotient test. The timing model
gets **zero** additional credit pending measurement.

## Proof check

Write R = 2^144, D = R^72. Fix the cell, block, state parameters
and a run of splits x+y=d. The address (m,role,older,s) is sufficient
only with these outer parameters fixed. After each original ceiling
the integer weights define a finite measure on addresses. Adding an
entry (z,w) increases the evaluation on any function F by w F(z),
whether z is new or already present. Thus by induction the result
of evaluation is unchanged by grouping. Take F to be the top or any
shifted panel coordinate at the fixed split. Preserve all original
term metadata checks, including zero-weight terms.

For each address the first contraction gives a top a < 2^135
and 51 coefficients each at most a. In a single slot H < R^51,
so H + a R^51 (1+R+R²+R³) has the stated digits and is below R^55.
Across a run the shift-add construction distributes over the sum
of slots. After shifting down s digits, the mask reads indices
s through 47+s and 51+s in each source slot. These are within
0…50 and 51…54 respectively, even on the last split. No neighbor
is read. The top copies are never used as panel coefficients.

Now expand the weighted sum by distributivity, before reducing any
digits. For each split its slot contribution has the form

    P + R^51 u,    P = sum over r < 48 of p[r] R^r,
    0 ≤ p[r] ≤ u ≤ pay + 2^135 sum(w) < R².

The pay term occurs once per selected coordinate, including the
top. The upper bound on P is (R+1)(R^48−1) < R^50. Therefore
the slot contribution is below R^53 (use u ≤ R²−1) and cannot
overflow D. Dividing out the slot base and taking the remainder
modulo D recovers precisely this number. Its quotient by R^51
is u. Equivalently shift by 72i+51 digits and retain 21 digits
as the script does. Keeping only one digit fails at P=0,u=R,
which satisfies the preliminary R² bound. Checking u+2^68<R on
the entire quotient justifies reading each p[r] separately and
adding 2^68−1 without a carry. This recovers the unfused rounded
coordinates and hence the same padded successor for the induction.
No guard, scalar or physical statement changes.

## Cross-check

Run the following at the repository root with the 84-row report
from Uniform2754WorkerThreeColumns.py --rows. The first script
writes an instrumented copy of the pinned replay to the pipe.

```sh
python3 -I -B docs/reduction/scripts/AuditBatchFuse2752.py ProductBatch2752.py |
  python3 -I -B - "$report" --fuse
```

The emitted program digest is
822cd5ab8b335179992bf1e5e8b715592bb87721014614b99fd27996e6263129.
For every split the additional loop uses the original list of
individual weights and the first contraction directly. It bypasses
the grouping, split transposition, four-copy construction and
fused masking. It reconstructs top and panel separately and checks
equality of the whole 72-digit slot before rounding, including all
unused digits, and the top projection after extraction. Inputs to
the first contraction are shared, so this isolates the new identity.

The replay passed all 376365 split rows and 33 exact rational
target checks and reproduced the 84-row report totals. Stdout
SHA256 d10addc59e03e9d7b49fcd45d5aa8d0078213be2cb5096414b6629ea783f8cae.
Counts of grouped terms are 1885129 before and 1678599 after.
The final stats field terms = 4198193 includes multiplicity by
run width. It must not replace the 4572309 single-work baseline.
The stated sensitivity is (33/32)·55749.16·1.5·206530/(4·4572309)
= 973.82547 CPU s, an allowance for extra work at equal rates.
The reported Python runs do not establish a Lean speedup. Spend
0 μG, reserve 16000 B inside PB or charge separately if needed,
moderate additional proof risk. No Lean validation here.

Supply the original ProductBatch2752.py from docs/reduction/scripts at 1ae4bcd6d. The generator checks its digest before transforming the text.
