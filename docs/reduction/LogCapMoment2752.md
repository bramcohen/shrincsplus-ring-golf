# The capped signing moment from the keygen tree estimate

## Approach and estimate

Use the 15-payment SignerLog.sub with instruction digest eb9d8170…51ce3.
The target for each fixed secret is the moment averaged over a uniform
message and a uniform oracle. Under the physical stage inequalities
below, the upper bound is **65517.526923 < 65536**. This allows the
HT3 tree exponent 395260 already available from keygen in place of
the strict sheet's 395198. It requires no new concentration estimate
for the top tree. It still requires correspondence and conditional
stage bounds on the capped machine.

Run [LogCapMoment2752.py](scripts/LogCapMoment2752.py) with python3
-I -B. It reads the [sheet](../../src/Uniform2752StrictSheet.lean)
and [census](../../src/Uniform2752ScreenCensus.lean), checks the
upward power witnesses with integer arithmetic and verifies the
15-level recurrence including bucket overflow. It also reproduces
the published 26-level price for comparison.

## One finite table

Fix sk. Choose D containing the tree footprint, all signing footprints
for this sk and every m, and all coordinates needed by the model,
including continuations beyond an early stop if used. The finite union
can be formed before drawing m or the table. For
[AverageSign](../../src/SignAverageMoment.lean) take queries = D and
count(m,g) equal to the actual number of charged compression blocks
at h = extend D ∅ g. This gives covers by inclusion and dominates by
reflexivity. It remains to prove the following real inequality, with
r = blockRate BUDGET_SIGN and T(g) the number of blocks in
KeygenTie.plan.tree sk at h.

    E_(m,g) r^count(m,g) ≤ 65536.

Charge HT3 by T and the seed by one block. The narrowed keygen tree
is a map of Top.root scanFull sk, so compBlocks_map erases the map.
Prove the signing startup comparison by matching the HT3 launch,
two-pass walk and early exits to the same root under h, including
block lengths and repeated queries. Use the path up to the return
before charging the seed. On a miss an unused seed and continuation
cost at least one. A successful-root path alone leaves the miss
case open. A worst-case allowance of 609051 blocks is too loose for this
comparison.

## Transfer of the tree moment

Put q = blockRate BUDGET_KEYGEN and θ = 395263/3744996. Then
0 < θ < 1 and (q^t)^θ = r^t for every natural t by
[the rate definition](../../src/HonestCostTransfer.lean).
Instantiate [Local.budget_iff](../../src/KeygenTreeMoment.lean)
on the **already enlarged** D using the path and fits in
[KeygenTie.keyEvidence](../../src/Top2752KeygenTieFull.lean) and
moment_2752. This gives E_g q^T ≤ q^395260. Taking the smaller
rate after this step is essential.

For each positive y use y^θ ≤ 1−θ + θ y, the tangent at one.
Apply it at y=q^T/q^395260. Average the inequality and multiply
by r^395260 to get E_g r^T ≤ r^395260. Equivalently use concavity
of x ↦ x^θ on the nonnegative reals. This is an unconditional
tree estimate. Never apply it to the law given an accepted pair.

The remaining estimate needed before multiplying is

    E_(m,g) r^count(m,g) ≤ zr V₀ E_g r^T(g).

Establish it by partitioning on the actual setup transcript at
fixed message, including the caller data needed in each subsequent
history. T must be fixed in the part, or expose the remaining tree
coordinates first while preserving the continuation law. On each
part the conditional estimate after paying the tree and seed is
uniform in the fixed data. Multiply by the part's actual weight
and r^T, then sum. No independence between tree cost and its output
is used. A bound on the unweighted mean of the continuation alone
does not justify this step.

## Conditional estimate on a live history

Use [the physical law](FSOwnerPhysicalMap2752.md) with the
[capped changes](Uniform2754WorkerThreeLogCap2752.md). Lock the
actual replies to all reached queries in each completed stage.
Unexposed coordinates must have their product law on each transcript
part. A revisit uses the stored replies and charges every call.
A repeated successful upper stage must make the same choice, with
the same inputs and search order, or stop the run before another
retry. Any failed stage on the same prefix has already excluded
this candidate. The capped directory overflow test must be part
of both executions. Do not treat a replay as an independent trial.

Let α be the acceptance mass from the census and zr =
1+29613885/10¹³ ≥ r. Number the stages owner, HT0, HT1, HT2
by 0,1,2,3, so that the outermost operation is HT2. Use z and
the weighted owner price Z from the sheet. For a fixed digest
substitute its actual width price for Z until taking the digest
mean. Use the hard factors

    H = (Z r^1250000, r^1870411, z₁₀, z₁₁)

with powers rounded up. For a fresh stage the two required estimates
bound the expectations of the charged exponential **times** the
respective outcome indicators. On success use the factors

    A = (Z Sr₀ + H₀ B₀, z₄ Sr₁ + H₁ B₁, z₅ Sr₂, z₆ Sr₃).

Here Sr is scaled by 10⁻¹⁰ and B has exponents 19,23,28,34 in
the denominator. On failure use

    f = (H₀ F₀, H₁ F₁, H₂(B₂+q₂^14), H₃(B₃+q₃^14)).

The qᵢ are the rounded screen rejection fractions. The Fᵢ include
shortage, refusal, no usable draw, enlarged-prefix loss and capped
bucket overflow. The checker uses the two-sided bound
2m(1+1/m+2⁻¹²⁰)^c / 2²⁵⁷ for modulus m and child capacity c.
It checks enough slack in B for the old prefix including this
additional event. For the two enlarged searches a success outside
the old good prefix incurs its full hard price times the old bad
mass. See [the nested prefix construction](FSOwnerRedesign2752.md).
These estimates must hold at each permitted revealed prefix. An
unconditional tail bound alone does not supply the two indicators.

Given the next retry bound v, start Y₋₁=z₇ and use
Yᵢ=AᵢYᵢ₋₁+fᵢv. This pays already successful upper work before a
lower failure. If the longest repeated prefix ends just above i,
replace those repeated prices by the product of Hₖ for k>i.
On these restricted sets the maximum width price is at most 6Z/5.
The unrestricted fresh majorant is nonnegative and affine in the
width price. Hence the full fresh average plus the following extra
charges bounds the paid contribution divided by α at j prior failures.

    m = (36/(2160·4992·512), 6/(2160·512), 6/2160)
    Y(v,j) = Y₃ + (6j/5) Σ_(i=0..2) mᵢ Yᵢ ∏_(k>i) Hₖ.

The m factors bound address intersections per earlier position.
A union bound suffices. The skip mass is at most
sⱼ=1−α+αj/360. Set V₁₅=1. For j from 14 down to 0 round

    zr α Y(Vⱼ₊₁,j) / (1−zr sⱼ)

up to a millionth. Every denominator is positive, Vⱼ≥1, and
zr(sⱼVⱼ+αY(Vⱼ₊₁,j)) ≤ Vⱼ. Induct on remaining scans. At a
moving-guard exit or at payment fifteen the remaining factor is
one, so early termination is covered. At any live state the next
scan consumes one block. A skip returns to j and a paid failure
to j+1, each with one fewer scan. At issue the terminal expense
is already included in z₇. This gives the uniform continuation
estimate with V₀=20323.946064.

Finally r^395260 ≤ z₀ zr^62. Multiplying the tree bound by
zr V₀ gives the stated result. The slack is greater than 18.47.

## Remaining proof work and cost

* Transport the actual top block count on both statuses. Prove
  the conditional estimates using the physical capped trace,
  including the handoff and saved history. The four fresh stage
  laws, width law, replay agreement and reset of the directory
  must all apply to the same state and hidden table.
* Use the tighter [owner count](FSOwnerCount2752.md) with cache
  fills, widths and the new limits. The termination row allowance
  of 2746229 owner blocks exceeds even the largest moment allowance
  of 852862+1250000. It cannot be substituted for this bound.
* Prove the rate change once for any finite table, and separately
  specialize budget_iff. Keep the table opaque. For the scalar
  recurrence provide upward rational witnesses per stage, then
  prove each of the fifteen affine inequalities by cross multiplication.
  Compute large powers by repeated squaring with upward rounding.
  This avoids reducing a finite expectation over a table in Lean.
  No measured build or closed machine instance is claimed here.
