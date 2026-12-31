# One Walk pass across widths after a chosen step

Fix a load q≥6 and a threshold b in {2,3,4,5}. Use
[WalkBill](Uniform2754WorkerThreeWalkBill2752.md) and
[SixInputs](scripts/Uniform2754WorkerThreeSixInputs.py).
This concerns the Walk price, separately from the analogous
direct calculation in [RetainWidthPool](RetainWidthPool2752.md).
For exact source keys a path can activate at most q spares
**in total** over blocks 2 through 4. This bounds the price
of moving the merge earlier than block 5.

## Normalize before merging

For width u let L_j be its deck at step j. Divide each
transition by L_j/L_{j+1}, which is

    D_j^q · 8 · (16 R_j)^(q+1).

For a rank term of multiplicity r the normalized multiplier is

    (g(e,l)/D_j^(e+l)) · r / (8 · (16 R_j)^(1+k+e+l)).

This holds also for the fresh start mode with its own demand
restrictions. In the first factor divide each admission rate
by D_j, by homogeneity of degree e+l. All marked coefficients
now use a common unit 1/2048. Since j≥2 the rank and radix
are common to all widths. The only remaining width dependence
in a step is in each spare rate N_j/D_j. In units of 1/4096
the rates for j=2,3,4,5,6 are respectively

    1+1/(u−1), 1+1/(2(u−1)), 1+1/(32(u−1)), 1, 1.

At seven both the direct-start price and the ordinary terminal
price use the common deck L₇. Normalize them by L₇. The
prescribed masses keep their original width-specific values.
Include weight(u,q)/2^192 on those masses exactly once. This
is equivalent to dividing by 2^192 L₁ in the forward sum
since each path starting at j formerly included L₁/L_j and
the normalized transition denominators telescope to L_j/L₇.

At blocks j≥b use the width-16 spare rates. They only
increase the nonnegative coefficient expansions. Sum all
three normalized incoming mass vectors at b entrywise, and
likewise the three prescribed vectors at each j≥b. Keep the
fresh and ordinary modes distinct. For the common maps A,S,

    ∑_u (Aᵀ M_u + Sᵀ P_u) = Aᵀ (∑_u M_u) + Sᵀ (∑_u P_u).

Induct through six and apply the common linear terminal
prices. The direct starts at seven remain separate from
ordinary modes. Thus one computation gives the combined
upper price. At b=5 this merge is exact. This equality
concerns rational maps, before any upward machine rounding.
To clear denominators one may multiply by common multiples
stage by stage. Using the same unscaled natural mass at
different original L₁ would not give the identity.

## A bound on the increase

Expand the nonnegative products into paths, and on a fixed
path let f_j count admitted spares at j, with zero for
blocks before the path starts. Let k_j,x_j,y_j be the
pre-step counts and n_j the total admitted. If the path
is active at two, then

    f₂ ≤ n₂ ≤ k₃+x₃,
    f₂+f₃ ≤ k₃+x₃+n₃ = k₄+x₄+y₄,
    f₄ ≤ q−k₄−x₄−y₄.

The middle equality uses y₄=x₃ and k₄+x₄=k₃+n₃,
independent of the survivor count. If the path starts
at three use f₂=0≤k₃+x₃, and at four or later the result
is immediate. Therefore f₂+f₃+f₄≤q.

Let r_b(u) be the ratio of the width-16 rate to the
original rate at b. The ratios decrease weakly with j,
since (1+x/15)/(1+x/(u−1)) increases weakly with x
for u≥16. Every path multiplier is thus increased by at
most r_b(u)^q. Sum this inequality against the original
nonnegative starts. The upper estimate on the increase
uses **exact counts** through step four. Do not apply it
to [WalkAgeCaps](WalkAgeCaps2752.md) paths, where y₄
could have been clipped. The upward width substitution
itself remains valid in a positive projected evaluator
whose remaining rules are width-independent.

## Price and cost

    python3 -I -B docs/reduction/scripts/WalkWidthCharge2752.py

Apply ceil(B(q,u) r_b(u)^q) to the individual installed
ceilings of WalkBill, conditional on those bounds. SHA-256
of the four reporting lines with LF is
`b8b7245146f05e9357f4a8af139e90a58ab92ef647383c2a23d1b3b31c2c2e34`.

| b | sum excluding small loads, billionths of μG | extra μG | saved ordinary transitions per load |
|---:|---:|---:|---:|
| 5 | 113464697411 | 0 | 4 |
| 4 | 114045713901 | 0.581016490 | 6 |
| 3 | 124465711763 | 11.001014352 | 8 |
| 2 | 139911270380 | 26.446572969 | 10 |

The saved transitions count two fewer maps per step b..6.
Each option also replaces three terminal dot products by
one for each applicable mode. No saving on tariff generation
is claimed. For a check using this route, compare the new
pooled value itself to a load budget before adding the small
payments, as in [RetainWalkBudget](RetainWalkBudget2752.md).
Use the weighted width sum in the joined inequality directly.
The table alone does not validate the new implementation or
supply the original individual bounds. The increases cannot
be added to unrelated replay deltas to certify a combination.

At b=5 even the projected 455565 keys of WalkAgeCaps at
4,4,3 would save 455565·2·4=3644520 dense ordinary visits
including both modes. At 10 μs twice this gives 73 seconds
before sparse elimination, ignoring the dot product savings
and merge costs. Allow 25000 extra source bytes for the
normalization and merge. This loop may overlap other savings
quoted for the same states. The seven-block kernel remains
to be costed end to end.
