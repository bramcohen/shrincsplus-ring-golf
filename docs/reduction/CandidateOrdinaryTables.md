# Candidate ordinary tables · item 13

**Paper inputs, conditional.** Generate one grid for both sums. Keep the physical
comparison and the common repair receipt as separate obligations.

## Grid and exact weight

Use [Event.width](../../src/Alias29ExternalEvent.lean#L11), t = 0,1,2 and
q = i+1 for i = 0,…,27. Include both endpoints of every range.

| t | width u | n | a | Product ALL, E and M₀ | Aligned D for both |
|---:|---:|---:|---:|:---|:---|
| 0 | 16 | 299520 | 745 | 6–27 | 1–5, 28 |
| 1 | 32 | 105984 | 820 | 9–26 | 1–8, 27–28 |
| 2 | 64 | 3200 | 828 | none | 1–28 |

Set K = 29·197 = 5713, T = 75723, s = K/4002, f = K/4379.
The selected-draw mass enters once. T counts tags and supplies no factor
in either sum. At the 2,754 control K = 4379, T = 98791. The underlying
[Short2755](../../src/Short2755.lean#L63-L76) normalization uses 4002.

    Z = 2^18 · 4992 · 2160 = 2826625351680       Zm = 2826571050756
    acc(K) = Z · 2^52 · 255^15 · floor(2^62 / 255^6) · K / 2^256
    P(t,q) = 2^18 · n · bank[t][q] / 2^200
    U(t) = acc(K) · 2^127 · a / (29 · Zm)
    W(t,q) = 10^6 · P(t,q) · U(t)                  in scaled μG
    C = (2^59 + 131) / (131 · 2^52)               fraction cutoff = C / U(t)

Read [bank](../../src/Alias29Pooled.lean#L8-L14) at q, skipping its leading zero.
P is [commonPrice](../../src/Alias29Normalize.lean#L24). U is s times
[unitCap](../../src/Alias29HeavySum.lean#L7) using [scale](../../src/Alias29Heavy.lean#L29),
[slots](../../src/Alias29Distinct.lean#L8-L9) and [Zm](../../src/Windows93.lean#L9).
The floor is 16773. C is 2^127 times [Alt131.c](../../src/Alt131.lean#L104).

## Two dimensionless columns before weighting

* **44 cells.** Use [Mean.aligned](../../src/Uniform2754ChainDetailedMeanMatch.lean#L25-L34)
  at index **zero**, with [initialInt](../../src/Uniform2754ChainDetailedPages.lean#L37-L55)
  and [subtotal](../../src/Uniform2754ChainDetailedSum.lean#L23-L44).
  For k = 0,…,q read vₖ = (Mean.pack u q >> 160k) mod 2^160.
  Set D = Σₖ choose(q,k)(u−1)^(q−k) vₖ / (u^q · 2^244).
  The full-grid control ceiling 26119.892198136 μG cannot replace these
  individual rows. The [reader](scripts/Uniform2754WorkerThreeOrdinary.py)
  includes the 44 packs, independently decoded from the control pages.
* **40 cells.** Use all entry refunds, quiet factor 39/40, growth 111/100.
  M₀ is lane zero. E uses lane 16 at width 16 and lanes 16,17 with
  weights 15/82,67/82 at width 32. The shared terminal threshold in
  positive lane r is (C/U(0)) · 16 · 2^44 · (k/q) · 2^(r−16) for
  terminal count k. Include the first-discard scalar payment in both.
  This Product recurrence has no equivalent definition in the control tree.
  Round upward at 244 fractional bits for scalar and guard inputs, 60 for
  rank prefixes before differencing, 20 for selection factors. Put
  pⱼ = 40+12(11−j). Round the detailed terminal at p₁₁, accumulate each
  preceding block at pⱼ₊₁+80 including the upward first discard, then
  round once at pⱼ. Keep width interpolation and root sums rational.

Use [alphabet](../../src/Alias29Alphabet.lean#L6-L36) multiplicities.
Blocks 0, 1, 2–7, 8–10 have digit sums 8, 9, 12, 12 respectively.
The [guard](../../src/Alias29ContactsRanks.lean#L7-L19) adds 22, total 147.
The candidate hypertree sums 435,396,434,397 are separate from these words.

## Output and checks

Use ASCII rows `q u E M0` in increasing (q,u) order, no header, one space,
LF, reduced nonnegative fractions `num/den` or integers. Emit D twice on
the 44 rows. Sum W·E and W·M₀ exactly. No 2^−20 μG rounding here.
These checks round each subtotal upward to 10^−9 μG **after** summation.

| Scaled μG | Excess | Mean |
|---|---:|---:|
| Product ALL | 9057.225203863 | 27802.602123923 |
| Aligned | 133.733789496 | 133.733789496 |
| Ordinary total | 9190.958993358 | 27936.335913419 |

SHA-256 of those 84 lines, including the final LF, is
`a5eb37e5c9ee1f4138cb072e8790c7720dd4052b09f8251e5913bf3f229ee4c9`.

Run the [Product generator](scripts/Uniform2754WorkerThreeProduct.py)
from this directory with Python 3.11+, a C++17 compiler, GMP and
`pkg-config` for `gmpxx`. It builds the [rank rows](scripts/Uniform2754WorkerThreeProductRows.cpp)
and [transfer](scripts/Uniform2754WorkerThreeProduct.cpp) in a temporary
directory. The default output has 40 rows (13,743 bytes, SHA-256
`48ce97c8f19cf7dac3ed8858c6c1cec7637ed0bf68e5ae46e67c020a2a25ce5e`).

```sh
python3 -IB scripts/Uniform2754WorkerThreeProduct.py >product40
python3 -IB scripts/Uniform2754WorkerThreeOrdinary.py --join product40 >grid
```

Use `--grid` on the generator for the same 84-line grid in one step,
`--all-cells` for Product alone before selection and `--check` to compare
the packed contractions with scalar lanes. These checks reproduce the
arithmetic. They leave the physical comparison open.

The reader needs only Python 3.11 or later. Use
`--aligned` for the 44 rows `q u 0xhexpack` (23,523 bytes, SHA-256
`bcec7b9c62da709cbd9aaac7e34201074bb8f0c885973dd41889c03b544e6f27`),
`--weights 5713` for `q u P U C/U W` or `--join FILE` for the complete
grid from 40 or 84 Product ALL rows. To verify the source independently,
`--check-pages DIR` reads the control root and small banks listed in the
script. All 1,302 lane-zero fields agree. Substituting the separate
WholeRoot table changes 271 of the exterior fields.

Add the same M1 = f · (2786815191/10^6) + s · ℓ once to each exact total
for L and M. The [paired bound](../../src/Uniform2754PairedLowComplete.lean)
is already at 4379. Rounding its coefficient to 2787 reproduces the
conservative trial. Keep ℓ as the common raw small deep receipt in μG,
including the 0.123 once. Its certification remains open. Header, high and
distinct-place costs are separate. No per-cell repair allocation is needed.

**The recurrence as equations.** The initial state, the transition and the terminal equation of the Product recurrence are written out on [CandidateProductEquations.md](CandidateProductEquations.md) (unreviewed; see its status paragraph).

## Independent generate-then-check path

From the repository root, with Python 3.11+ (standard library only):

```sh
out=$(mktemp -d)
python3 -B -m generators.CandidateOrdinaryTables > "$out/CandidateOrdinaryTables.txt"
python3 -B -m generators.CandidateOrdinaryTables --check "$out/CandidateOrdinaryTables.txt"
manifest="$PWD/data/CandidateOrdinaryTables.sha256"
(cd "$out" && shasum -a 256 -c "$manifest")
```

[CandidateProductRows](../../generators/CandidateProductRows.py) derives the
2,204 survivor rows and 5,863 rank rows from `src/Alias29Alphabet.lean`.
It uses the maximum observed digit for each day, not the four-day sum.
[CandidateProduct](../../generators/CandidateProduct.py) uses those rows and
`src/Alias29ContactsRanks.lean` to evaluate all 40 cells by the
[written equations](CandidateProductEquations.md). It computes scalar radii
in units of 2⁻²⁴⁴ before reducing fractions. Neither step uses the Product scripts
or consumes precomputed Product rows.

[CandidateOrdinaryTables](../../generators/CandidateOrdinaryTables.py) checks the
three §5 digests, reads the 44 pinned packs via the existing reader's
`--aligned` mode, and decodes and joins them independently. Before emitting any
rows it checks all six rounded subtotals using `src/Alias29Pooled.lean` and the
[84-row manifest](../../data/CandidateOrdinaryTables.sha256). `--check` alone
checks the supplied grid's encoding, sums and digest without regenerating it.
The focused tests in [tools](../../tools/test_candidate_ordinary.py) exercise
worked examples; they do not run the full generator.

This checks conditional arithmetic, not the provenance of the aligned packs,
the physical comparison, the common receipt or a Lean proof.

## Clipped-square column (`quoteDiag`) for the offset window

*Status: a math worker's computation, 26 December, reproduced once by the lead (the generator's output matches the manifest), not yet checked by a second reader. It replaces an earlier column (2,137.17) whose Product entries used a combination of lanes with a negative coefficient, so could not be proved from the one-sided lane bounds. Every step here is an upper bound. The total, 4,337.97, is under the 5,480.44 the proved instance allows. Each cell's entry is still a per-cell obligation.*

**Second reader's findings (26 December), open.** (1) Step 1's helper-splitting inequality δ(Σθ, Σz) ≤ Σ δ(θ, z) is false in general (θ = (1,1), z = (4,0) gives 2 ≤ 1); it holds when every z_a ≤ 2θ_a, and the true general form adds Σ(z_a − 2θ_a)^+. The linked allocation lemma is the unclipped Cauchy–Schwarz bound, not this. Whether the recurrence ever splits with z_a > 2θ_a, and so whether the total moves, is not yet determined. (2) The cumulative-ceiling edge weights are conservative only for lane values nonincreasing along the lanes, which holds for the fee but not for δ (at most about 2^−60 relative per entry). (3) The 256-bit slot bound is unverified. (4) The i = 1 lane shift at block 0 and the fallback for k > 8 need justifying for δ. Aligned entries are unaffected.

At K = 5713 (`s = 5713/4002`), [Moment.cut](../../src/MomentPrice.lean#L10) and
[Moment.fee](../../src/MomentPrice.lean#L11) at
[cutoff](../../src/Uniform2754HeaderPWindows.lean#L11) `b = s·(78/100) = 2561/2300`
(`2b = 2561/1150`) split `fee(b,x) = (x−cut(b,x)) + cut(b,x)^2/(4b)`. Put
`δ(θ, z) = min(z, 2θ)^2 / (4θ)` and `β_u = b/U(t)` so
`cut(b,U(t)Z)^2/(4b) = U(t)·δ(β_u, Z)`, and emit one dimensionless upper bound
`Q(q,u)` per cell before weighting by `W(t,q)` (`M1` kept linear outside `cut` via
[Moment.optimalAt](../../src/MomentPrice.lean#L15)):

* **40 Product cells (one-sided recurrence).** Run the backward Product recurrence
  directly on `δ(θ, z)` with guard thresholds
  `θ_{q,k,r} = (b/U(t))·u·2^44·(k/q)·2^(r−16)` (`1 ≤ r ≤ 48`, reading root lane
  `16` at both `u = 16` and `u = 32`). Every step is an upward-rounded upper bound
  in the same direction as the Product excess:
  1. helper splitting uses `δ(Σ θ_a, Σ z_a) ≤ Σ δ(θ_a, z_a)`
     ([Alias29.allocation](../../src/Alias29Allocation.lean#L16)), monotonicity of
     `z ↦ δ(θ, z)`, and homogeneous lane shifts `δ(θ, 2^(−d) z) = 2^(−d) δ(2^d θ, z)`;
  2. the two non-dyadic threshold steps — block-`0` survivor counts
     `i ∈ {3, 5, 6, 7}` (`2/i = κ·2^s`) and block-`3` quota ratios
     `χ = 16q/(q + 30·pairs) = κ·2^i` — have `κ ≥ 1` and replace the two-lane
     secant by the pointwise upper bound `δ(κθ, z) ≤ κ·δ(θ, z)`;
  3. the `j = 11` guard averages `δ(θ, X)` on the exact `1020`-target histograms
     for `(1,0), (2,0), (1,1)` and uses the concave upper envelope on `[0, 1]`
     outside them (`μ/(4θ)` when `2θ ≥ 1`, `min(μ/2, θ)` by Jensen when `2θ < 1`),
     while lane clamping uses `δ(θ, z) ≤ z` at `r ≤ 0` and `2θ_{q,k,48} ≥ 1`
     (`δ(θ', X) = X^2/(4θ') ≤ δ(θ_48, X)`) at `r ≥ 48`.
* **44 Aligned cells.** By [Moment.optimalAt](../../src/MomentPrice.lean#L15) at
  `y = 0`, `δ(β_u, z) ≤ z/2 ≤ fee(β_u, z) ≤ z` for `z ≥ 0`, so `Q(q,u) = D(q,u)`
  reuses the 44 index-zero `Mean.pack` values with no new inputs.

Emit 84 ASCII rows `q u Q` (`12,939` bytes, SHA-256
`69a3fedd108260b2ffdaa81fac1befb098f7b283f55803cf0c43ba5a9f0b8ae7`) and round
`W·Q` upward to `10^−9` μG **after** exact summation:

| Scaled μG | Clipped square (`W·Q`) |
|---|---:|
| Product ALL | 4204.241168416 |
| Aligned | 133.733789496 |
| Ordinary total | 4337.974957912 |

```sh
out=$(mktemp -d)
python3 -B -m generators.CandidateOrdinaryDiag > "$out/CandidateOrdinaryDiag.txt"
python3 -B -m generators.CandidateOrdinaryDiag --check "$out/CandidateOrdinaryDiag.txt"
(cd "$out" && shasum -a 256 -c "$OLDPWD/data/CandidateOrdinaryDiag.sha256")
```

[CandidateOrdinaryDiag](../../generators/CandidateOrdinaryDiag.py) checks the
survivor digest, `2θ_{q,k,48} ≥ 1`, all three clipped-square subtotals, and the
[84-row manifest](../../data/CandidateOrdinaryDiag.sha256) (generated data stays
out of git; physical block comparison remains open with item 13).
