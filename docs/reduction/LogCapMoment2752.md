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

## Shorter formal interface

Use [initial_of_tree](../../src/PaidRetry2752.lean) with setup
equal to T+1. Its weighted AM–GM proof already allows T+4, hence
the same seed is covered even on an early exit. Leave the seed
charge at r rather than rounding to zr in the estimate before
the tree transfer. It suffices to prove

    E_(m,g) r^count(m,g) ≤ E_m E_g r^(T(g)+1) · 20324,

where the constant multiplier is inside the mean. The conditional
argument above gives this with V₀ ≤ 20324. For the comparison to
value2752 use the small integer witness

    20324^45 ≤ 2^644,
    644 · 3744996 ≤ 16 · (3744996 − 395264) · 45.

Raise both nonnegative sides to power 45, use monotonicity of
real powers of two, and compose under the two expectations.
This avoids expanding any sheet or table in the budget proof.
Use the same keygen submission as the local path, allowing a
separate signing submission with the same tree-cost comparison.

## Finite table interface for the physical hypotheses

For each scan cut i and each pair x of message and table record
the fee already charged and either the live payment count j<15 or
a terminal flag. Quote r^fee times Vⱼ when live and r^fee otherwise.
Use a separate terminal outcome from the first top miss onward.
The setup trace bounds the initial fee by T+1 and starts at j=0
or terminal. The final cut is terminal and its fee dominates the
actual program count. Use 2²⁵ cuts of transition, freezing terminal
states by nonincrease of their quotes.

For a fixed i and j let W denote the mean of r^fee times the
indicator of that live class over the entire table and message
space. All formulas use unnormalized masses, so no positivity of
W is required. Bound the next quotes on skips by W times the skip
coefficient. On replay bound them by W times the shared coefficient.
In these coefficients include zr and, on replay, α and the entire
sum of repeated terms. For the all-fresh majorant use intermediate
bounds at the three inner cuts. Normalize their units so the
outer bound is W times zr α Y₃. The owner inequality pays its
hard failure factor and the weighted successful continuation. For
HT0, HT1 and HT2 use the two coefficients of the corresponding
affine step. The final bound follows by monotonicity of each
success multiplier. The contracts only require these bounds after
summing weighted transcript parts. In particular the single width
average is performed before applying the owner inequality.

The sum of the three contributions is at most W Vⱼ by the scalar
check. Summing over the fifteen live classes and the terminal class
shows that the mean quote cannot increase. Induct on i and compare
the last quote to the actual cost. At the initial cut bound the
mean by r times 20324 times the signing-rate tree moment. Apply
the tangent transfer above. The final comparison uses
395260+1+room ≤ 3744996. Proof cost is one finite sum interchange
per class split and induction on the number of transitions. There
is no expansion of the 2²⁵ transitions or the underlying tables.

For the formal [Sheet](../../src/SignLogCapMomentFlow2752.lean)
use value j = Vⱼ, skip j = zr sⱼ Vⱼ and shared j = zr α
times the replay sum including 6j/5. Take owner j = zr α Y₀,
gain k = A_(k+1) and loss k j = zr α f_(k+1) V_(j+1).
The three inner accounts have units W zr α times the respective
tail estimates. They can be upper estimates throughout. Their
connection to the actual all-fresh charge occurs in the HT2
inequality. Trace.kind partitions by skip, replay and fresh
at each live cut. A current terminal cut has no charged kind.

[tree_rate](../../src/SignLogCapMoment2752.lean) uses budget_iff
and the tangent proof directly. [scans](../../src/SignLogCapMomentSteps2752.lean)
uses only the sheet and physical hypotheses. Finally
[average](../../src/SignLogCapMomentAverage2752.lean) builds the
model on D for a given secret. The hypotheses are explicit.
No particular sheet instance or physical trace is inferred by
this construction.
