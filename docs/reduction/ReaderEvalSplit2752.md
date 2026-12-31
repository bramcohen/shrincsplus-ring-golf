# Small multipliers in the signed moment recurrence

W19.40 is incremental on W19.39. It changes the repeated
multiplication inside each record, leaving the grouping,
query order and final equalities alone. In particular it
does not rely on a bound on a partial signed sum.

For any active form store its coefficients l,h before applying
the 1632-bit displacement. The constant sum bound of W21.51
gives l+h ≤ 128·2025 < 2^18. Both fit in one 136-bit field,
so the packed key l+h·2^136 used in W19.38 determines them
uniquely. At a record the running integer z has arbitrary
sign. Use z·l plus z·h shifted left by 1632. Drop zero
multipliers before shifting and adding.

## Statement for transcription

```lean
def scaleShift (z : ℤ) (r : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs <<< r : ℕ) : ℤ)
  else ((z.natAbs <<< r : ℕ) : ℤ)

theorem split_update (z : ℤ) (l h r : ℕ) :
    z * (l : ℤ) + scaleShift (z * (h : ℤ)) r =
      z * ((l : ℤ) + (h : ℤ) * 2^r)
```

For any integer t the natural shift on its magnitude gives
|t|·2^r. In the negative branch the outer negation restores
t·2^r and in the other branch |t|=t. This includes t=0.
Substitute t=z·h and distribute to prove split_update.
The right side at r=1632 is exactly the original update in
W19.39. Induction on exponent steps preserves every emitted
coefficient and hence each later merge. Never shift a negative
quantity by first truncating it to a natural.

## Evidence and price

The extended scripts/ReaderEvalMoments2752.py checks every
split update against direct multiplication, including negative
and zero partial sums when encountered. Use the same S sizes.tsv
as W19.39. All 396 answers match the two source banks.

| Boundary | Both parts | High only | Low only | Small multiplications |
|---|---:|---:|---:|---:|
| 11 shared groups | 222855 | 71832 | 25964 | 543506 |
| 61 original modules | 445725 | 226903 | 63469 | 1181822 |

For the first row 294687 multiplications originally have a
nonzero high part and therefore an operand at least 1633 bits
wide. For the second row this count is 672628. The cost is
additional scalar operations, shifts and sign handling. Test
especially the high-only path, where the multiplication count
does not grow. Allow +3500 B incremental, 0 μG and zero CPU
credit pending measurement. Keep the original multiplication
if the extra reductions dominate. Do not add a second saving
for delayed shifts during candidate generation.
