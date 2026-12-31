# Group equal centers before the pooled moment loop

Start with [LateMoments](LateMoments2752.md) and the two signed
accumulators there. This option replaces the point cache PC and
retains GM. It uses no extra price margin.

## Changing radix

In Uniform2754ChainFootprintCeiling, generalize boundPair_eq with
the very same parameters, rows, lifted, thin, covered, hk and hs,
adding R : ℕ and hR : budget u b d (N-d) i < R. Replace its conclusion by

    read N k s R (fast u b d R (R^(N+1)) (N-d) i o) =
      Blend.combine A N k d i o s

Keep the proof through rewriting conv at lim. In simp only omit
boundPair. In grid_read use lt_of_le_of_lt lim hR in place of
Nat.lt_succ_of_le lim. This works for both flags o. Instantiate
twice using Gather.rows, lifted, thin and covered as in combined,
once with the old successor and once with the proposed radix.
Transitivity gives equality of the two reads at every checked
index. Use the same translation from Gather.fast to Sums.fast as
in LateDirectBankSumsEq. Discharge the finite family of hR goals
with the closed check on Sums.budget and its defining equality to
Gather.budget. The budget is independent of the chosen R.

For R=2^w the read is a right shift by w*((N+1)*k+s) followed
by remainder modulo R. Indeed division by the block power shifts
by w*(N+1)*k. The following block remainder drops a multiple of
R^(N+1), which after division by R^s contributes a multiple of R
since s≤k+d≤N. This formula is applied **after** combining the
signed sums and truncating below at zero.

## Point order and aggregation

The page witness contains the point id x+10*y+100*z+1000*w
in 14 bits followed by its mass in a fixed width. Strip a six-bit
page tag before extracting up to 128 fields. A sufficient validator
checks every id below 10000, positive mass equal to fastMass at the
decoded coordinates, and equality of the following two natural sums.

    ∑ decoded entries, 16384^id
    ∑ entries in Sums.points b, 16384^id

Check both lengths below 16384. For either list the coefficient at
id j equals its multiplicity by finite distributivity. Every count
is bounded by the length, so taking remainders and dividing repeatedly
by 16384 proves equality of all counts. The original scan ranges
over the four digits and stores exactly the positive masses. Decimal
division recovers each coordinate and the mass check recovers the
entire tuple. Thus the decoded list is a permutation. This validation
is needed once per alphabet. A cheaper equivalent is to guard every
insert into a 10000-bit set against an already occupied bit and
compare with the corresponding set from the original scan.

For each entry write C=a+bR for PairLite.center. The key consists of
the within-cap flag for the last axis and the pair (a,b). Put
h=mass times the false-output tariff, retaining its sign. For any
run of equal keys and every natural k,

    (∑ p in run, h p) * (C : ℤ)^k = ∑ p in run, h p * (C : ℤ)^k.

This is sum_mul and does not assume h is positive. Process consecutive
runs, checking equality of keys as they are read. Unsorted keys only
lose sharing. Maintain one current run total and the GM moments of
completed runs. On a key change flush the old total by repeated
multiplication by C, then start the next run. Flush at end too.
A zero total needs no updates. A zero C still contributes at k=0.
The displayed equality maintains the invariant, so the original GM
fold, T5 sign change and truncation give the required result.

## Arithmetic and sensitivity

Run python3 -I -B docs/reduction/scripts/LateBuckets2752.py.
Stdout SHA256 a75a8a276406bb4f97bd0ee6024e10f7168270f09d1e0121c22347b1fdf7a8e2.
Each alphabet line also gives the SHA256 of its space-separated hex
pages. The driver checks the decoded dictionary directly and uses
the grouped signed values with the existing price reader. All
171100 inequalities passed, including zero-budget columns. The
shared family generator is consumed one alphabet at a time.

| f | w | nonzero budget columns | point advances | grouped advances |
|---|---:|---:|---:|---:|
| 1 | 448 | 29 | 309778 | 160776 |
| 2 | 448 | 29 | 309778 | 160776 |
| 3 | 512 | 29 | 309778 | 160776 |
| 4 | 576 | 56 | 1182434 | 657833 |
| 5 | 576 | 56 | 1008324 | 592731 |

An advance multiplies an existing power-weighted contribution by C.
For families 4 and 5 the ratio is 1250564/2190758. The wider
radix can increase cost per advance and per tariff. Mean budget
bit lengths over active columns are 27430/56 and 28220/56. Thus
a quadratic width penalty alone might consume most of the benefit.
Grouping is also valid with the original radix per column.

Reserve 33576 literal bytes plus 24424 page and permutation code,
18000 grouping and 14000 radix bridge. Use GM's central two-pass
residual arithmetic allowance 2·1853.93·0.5·0.25 = 463.4825 s.
Model 20 percent net arithmetic reduction including width effects,
then charge 60 s for extra checking. At zero reduction the cost is
60 s. Count no separate PC credit and no credit for shifts. Test
both radix choices before selecting either. Lean validation is open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.BG | 2 | astra-w17 | LateBuckets2752 after GM instead of PC, full arithmetic pilot | 0 | +90000 | −32.6965 |
