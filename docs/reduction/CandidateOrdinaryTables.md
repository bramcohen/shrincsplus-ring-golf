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

*Status: a math worker's computation, repaired 26 December in response to a second reader's four findings, reproduced once by the lead (the generator's output matches the manifest), not yet re-checked by the second reader. The total (6,991.69) exceeds the 5,480.44 the current proved funding instance allows; a re-tuned instance (share 0.36, cap 21,150, heavy 1,150, giving 7,046.28) is proposed and must be proved. Carries `(z − 2θ)^+` (`Moment.fee`) through the backward Product recurrence so helper splitting follows from [Alias29.paths](../../src/Alias29Allocation.lean#L31-L38) and lane monotonicity/convexity follow from [Alias29.quoteMono](../../src/Alias29Clip.lean#L58) and [Alias29.quoteGrid](../../src/Alias29Clip.lean#L45), then applies the exact root envelope `δ(b, Z) ≤ min_{0 ≤ d ≤ 15} (2 − 2^(−d))^(−1) fee(2^(−d) b, Z)`. Each cell's physical block comparison remains a per-cell obligation with item 13.*

At K = 5713 (`s = 5713/4002` = [ratio point2752](../../src/Uniform2752FinalPFundedOffPointA.lean#L111)),
[Moment.cut](../../src/MomentPrice.lean#L10), [Moment.fee](../../src/MomentPrice.lean#L11) and
[ordDiag](../../src/Uniform2752FinalPDiagDischarge.lean#L69) at reference `width = 78/100`
and lifted [cutoff](../../src/Uniform2754HeaderPWindows.lean#L11) `b = s·width = 2561/2300`
satisfy `b / U(t) = width / Load.unitCap(t)` because `U(t) = s · Load.unitCap(t)`
([cap_scale](../../src/Uniform2754DrawPPrice.lean#L16)). Put
`δ(θ, z) = min(z, 2θ)^2 / (4θ)` and `fee(θ, z) = δ(θ, z) + (z − 2θ)^+` (with `fee(0, z) = z`),
and emit one dimensionless upper bound `Q(q,u)` per cell so that setting
`quoteDiag t (q−1) := Load.unitCap(t) · Q(q, u_t)` gives
`10^6 · ratio(point2752) · Reentry.tableCost(quoteDiag) = Σ W(t,q) · Q(q,u)` (`W` carries `s` once,
matching `(F·L)` on the right-hand side of `diagL`):

* **40 Product cells (convex `fee` recurrence + root `λ`-envelope).** Run the backward Product
  recurrence on `fee(θ, z)` with shared positive-lane guard thresholds
  `θ_{q,k,r} = (b/U(0))·16·2^44·(k/q)·2^(r−16)` (`1 ≤ r ≤ 48`) and the pinned `5,863` rank rows of
  [CandidateProductRows](../../generators/CandidateProductRows.py) (`M1` kept linear outside `cut` via
  [fee_split_opt](../../src/Uniform2752FinalPFromDrawsOffsetA.lean#L148)):
  1. **Helper splitting and block-`0` `i' = 1` shift:** `fee(Θ, Σ z_a) ≤ Σ fee(θ_a, z_a)` whenever
     `Σ θ_a ≤ Θ` ([Alias29.paths](../../src/Alias29Allocation.lean#L31-L38) with `p_a = θ_a/Θ`,
     `y_a = min(z_a, 2θ_a)`), avoiding the `z_a ≤ 2θ_a` side condition that bare `δ` violated on
     disconnected (`θ_a = 0`) and low-lane (`2θ_{q,k,r} < 1`) routes. On a single branch of bin `β`
     and dyadic threshold share `2^e θ` (including `e = −4`, i.e. `θ/16`, when `i' = 1` at block `0`),
     1-homogeneity ([quoteScale](../../src/Alias29Clip.lean#L66)) gives
     `fee(2^e θ, 2^(−β) z) = 2^(−β) fee(2^(β + e − m) θ, z)` with equality;
  2. **Monotonicity, secants, and 60-bit cumulative ceilings:** `θ ↦ fee(θ, z)` is globally convex
     and nonincreasing on `[0, ∞)` ([quoteGrid](../../src/Alias29Clip.lean#L45),
     [quoteMono](../../src/Alias29Clip.lean#L58)), so every secant split (block-`0` `i' ≥ 3`,
     block-`3` `quota`, and root `u = 32` weights `15/82, 67/82`) is an upper bound, lane vectors
     satisfy `V_j^(0) ≥ V_j^(1) ≥ … ≥ V_j^(48)`, and cumulative 60-bit upward rounding before
     differencing is conservative by summation by parts;
  3. **Guard, `k > 8` fallback, and 256-bit slot check:** at `j = 11`, `x ↦ fee(θ, x)` is convex on
     `[0, 1]` with `fee(θ, 0) = 0`, so `E[fee(θ, X)]` is evaluated exactly on the `1020`-target
     histograms `(1,0), (2,0), (1,1)` and bounded by `μ · fee(θ, 1)` outside them. For `k > 8` at the
     root, `R_0(q,u,k)/2^244` bounds `E[Z | K_0 = k]` and `δ(β_u, z) ≤ z/2`, so `(1/2) R_0(q,u,k)/2^244`
     bounds `E[δ(β_u, Z) | K_0 = k]`. Because `V^(0) ≥ V^(r)` and `all_w = flat + Σ wt`, every 256-bit
     lane accumulator is at most `acc_top` (`142` bits maximum across all 40 cells before `>> 68`,
     asserted `< 2^256` at every visited state);
  4. **Root `λ`-envelope (`1 ≤ k ≤ 8`):** pointwise for all `λ ∈ (0, 1]` and `Z ≥ 0`,
     `δ(b, Z) ≤ (2 − λ)^(−1) fee(λ b, Z)` (tight at `Z = 2b`), and `δ(b, Z) ≤ Z/2`. Taking
     `λ = 2^(−d)` (`0 ≤ d ≤ 15`) reads root lane `16 − d` at `u = 16` and
     `(15/82) lane_{16−d} + (67/82) lane_{17−d}` at `u = 32` from the same root panel.
     *(Evaluating `d = 0` alone without the `λ < 1` envelope gives `9445.010844633` on Product and
     `9578.744634129` total with `k > 8` unhalved, or `9378.337500728` and `9512.071290224` with
     `k > 8` halved.)*
* **44 Aligned cells.** By `δ(β_u, z) ≤ z/2 ≤ z` for `z ≥ 0`, `Q(q,u) = D(q,u)` reuses the 44
  index-zero `Mean.pack` values unchanged (`D(q,u)/2` would lower Aligned to `66.866894748` μG and
  the total to `6924.821721943` μG).

Emit 84 ASCII rows `q u Q` (`13,132` bytes, SHA-256
`01fff900e996d26641bed3db3d7dc0848a26817a60ba3b9a4df008b34cc8680b`) and round `W·Q` upward to `10^−9` μG **after** exact summation:

| Scaled μG (`s` included once) | Clipped square (`W·Q`) |
|---|---:|
| Product ALL | 6857.954827195 |
| Aligned | 133.733789496 |
| Ordinary total | 6991.688616691 |

## Pinned-bound totals at the candidate

*Status: a math worker's computation, 26 December, reproduced once by the lead (the generator's output matches the manifest), not yet checked by a second reader.* [CandidatePinnedBounds](../../generators/CandidatePinnedBounds.py) evaluates the 84-cell grid on the fee (the quantity the regular bound prices; this is **not** the published excess column, which prices a different function) and on the mean, and checks the three scaled totals of [Uniform2752FinalPPinnedBounds.lean](../../src/Uniform2752FinalPPinnedBounds.lean) at the candidate's ratio 5713/4002, reading the 2,754 constants it reuses from the Lean sources. Totals (units of 10^−6): mean 38,317.67 against 40,000; regular 19,960.29 including the fixed forecast reserve; high 1,194.52. A closing choice is a = 19,961, d = 1,195. With the tighter heavy bound on main ([Tail2754.reducedHeavy](../../src/Uniform2754Tail.lean), +92 instead of +168) the high total is 1,086.03 and d = 1,087 closes. The aligned entries of the clipped-square column may be halved (the clipped square is at most half its argument pointwise), which lowers that column's total from 6,991.69 to 6,924.82.

Conditions: (1) the repair and deep high terms use the carried **conditional** deep receipt bounds (ℓ = 4,725.315544 and D = 569.156, [CandidateObligations.md](CandidateObligations.md)); at the conservative D = 1,012.982 the high total needs d ≈ 1,829, which no instance proved so far allows. (2) No certified plan for the candidate exists on main; the inequalities are stated for a plan with a certificate, and the candidate's tables are not yet packaged as one. (3) The fee grid gives 9,578.74 for the ordinary part, where the published excess column gave 9,190.96, because the bound prices the fee, not the excess.

```sh
out=$(mktemp -d)
python3 -B -m generators.CandidatePinnedBounds > "$out/CandidatePinnedBounds.txt"
python3 -B -m generators.CandidatePinnedBounds --check "$out/CandidatePinnedBounds.txt"
(cd "$out" && shasum -a 256 -c "$OLDPWD/data/CandidatePinnedBounds.sha256")
```

Both commands read the four Lean bounds from the named theorem statements
(`primaryLowClosed`, `budgetThree`, `within109`, `reducedHeavy`). The reader
expects the current literal forms through `:=`, not arbitrary Lean expressions.
It ignores line and simple block comments and rejects ambiguous matches, nested
comments and strings in these files. This checks source text, not elaboration.

