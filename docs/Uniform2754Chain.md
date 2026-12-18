# Return timing across blocks

[Spread by age](uniform2754_chain_spread.csv) · [Two helpers sharing a target](uniform2754_chain_shared.csv) · [Scenario totals](uniform2754_chain_summary.csv) · [All widths and loads](uniform2754_chain_detail.csv)

These are numerical experiments. No Lean slippage or workbook changes are implied. The cost unit is scaled μG. Lower cost and higher room are better.

## Budget comparison

| Assumptions | Direct cost ↓ | Room ↑ |
|---|---:|---:|
| Peak in every slot for H, W omitted, hard4 | 16,210.11 | −2,758.27 |
| Short peak for H, W omitted, peak48 | 11,175.47 | 2,276.37 |
| Short peak for H, W charged double throughout, older48 | 14,082.22 | −630.38 |
| Short peak for H and slot-specific W, slot_sensitive | 12,919.23 | 532.62 |

For the slot-sensitive test, deleting all detailed transitions with at least two H arrivals decreases the cost by 163.92 μG (1.27%). That is the value of the entire class in this comparison, not the error from correlation. The spill term for crowded states remains in both runs. The ordinary mean is 26,521.64 against the separate 31,078.74 ceiling.

The comparison holds the [unsplit R2 forecast](Uniform2754LoadComparison.md) fixed and assumes the direct ceiling can be revised to use any savings. The resulting direct budget of 13,451.84 includes 306.28 of previously projected room. The math still needs a history-to-route bound, justification of the shifted continuation prices for these new weights, and compatibility with the first-miss and terminal calculations. The positive scenario is a feasibility estimate. The next priority is the handoff from actual histories to the two recently eligible cohorts, including the handling of shared targets. None of the new figures are certified end to end.

## Recheck after two corrections

The earlier projection of 1,199.66 μG was overstated. In the auxiliary calculation for the first slot, a synthetic role incorrectly reduced the number aging into W. At H=0 it even produced a negative count. The corrected code captures the physical destination before changing the test profile and checks nonnegative W at every entry. The large-state terminal envelope must also divide by sqrt(λ) per older ticket, since the whole recent population might be W. The previous divisor λ assumed all H. The corrected run replays all 31 scenarios. Neither correction is Lean slippage.

## The one-site difference

After n independent fair helper bits from a fixed site, the helper is uniform over a consecutive interval of length 2^n reduced modulo 2049. At n=11 exactly one site is missing. Against a uniform distribution on 2049 sites the total variation is 1/2049. Against the fresh **noncenter** rate, each particular active route costs at most the reference rate at n=11. Some of that interval may already have met the target. Conditioning on silence can change the denominator.

For a given target direction string and starting offset d, the helper offset after n steps is 2^n d + H − Y modulo 2049. Here H and Y are the two n-bit suffixes. A specified entry requires one alternate parent and one direction. The fresh reference is 1/4096. The following ratios average over fair target directions and include the next direction. They use the offset immediately after the exit, so n=10 refers to the check eleven slots after that exit.

| Absolute starting offset | n=9 | n=10 | n=11 |
|---:|---:|---:|---:|
| 1 | 0 | 1.999023 | 0.999512 |
| 2 | 3.996094 | 0.000977 | 0.999512 |

For two independent helpers starting at the same signed offset, average the **product** of their conditional probabilities over the same target. At n=11 the ratio of this joint entry probability to the product of the marginals is 2048/2047. At n=10 for offset 2, the ratio is 2048 because both need the same extremely rare target direction pattern. Even there the absolute difference is only 1.164 × 10⁻¹⁰ for a specified pair. This check uses independent suffixes with a common target, without conditioning on coverage of earlier blocks.

## How the stress tests work

The sweep uses widths 16, 32 and 64 and loads 1 through 28. It carries the two counts of blocked companions and the following count, then additionally distinguishes the newly eligible cohort H in the pricing step. The older-cohort tests also retain W, the number from H still inactive at the next block. This tests what can be achieved with extra history. A bound using only the two inputs to the original lookup remains open.

The ordinary active rows come from signed threshold differences on the rank alphabets. They retain the duration split, survivor count and twelve bins used for the continuation price. Empty interior boundaries are separated by inclusion-exclusion before shifting the continuation index by bin minus number of arrivals. The numerical comparison uses lane 16 and checks the ordinary mean separately. The 1,066 nonzero totals for each ordinary alphabet through eight active companions match independent mask enumeration, including all 14 numerical pilot entries. The bin interpretation and the physical event comparison still require proof.

For the first block of eligibility the earliest n can be 6, 7, 8, 9 or 10. With one newly eligible arrival the test maximizes the entire continuation against four slot profiles (4,2,1,1), (0,4,2,1), (0,0,4,2) and (0,0,0,4). A late start with an ordinary 2× peak is dominated by one of these. Linearity in a single arrival lets us recover the four slot contributions before taking the maximum. With multiple newly eligible arrivals the calculation charges 4× to each, everywhere. It does not assume that their preferred slots are distinct. A hypothetical deletion run measures the size of the entire allowance for these cases, including genuine contributions. It is not a valid savings claim.

For W only the first slot can have fewer than 11 fresh bits. The older48 test charges these companions 2× everywhere. The slot_sensitive test charges the extra only at slot zero when there is one ordinary arrival and no H arrival. More complicated joint cases keep the loose price. Both tests grant the quiet route full mass, with no discount for inactivity. Both use 48/2048 at the terminal guard for H and W, 6/2048 for older eligible companions. Earlier peak-only tests omit W. The normalized scenarios are sensitivities under assumed distributions. They cannot replace the unnormalized stress tests.

Above eight active helpers we waive the current digit checks, retain survivor counts and use a separate backward mean envelope. For each follower count, take the maximum over possible newly eligible counts of the remaining bill divided by a penalty for that cohort. Pay a factor λ per newly blocked departure. In the two-cohort stress test the inductive penalty is λ^(X+Y+H) times sqrt(λ)^W, with λ=1.1664. The incoming X and Y charges cancel when aged. H may leave W next time, consuming half its exponent. The envelope therefore maximizes over H+W with divisor sqrt(λ)^(H+W) and charges all these arrivals the peak. The fallback column is a separately propagated diagnostic. Its maximizing route can differ from the main bill's choice.

Reproduce with `sh uniform2754_chain.sh` using NumPy, GMP, and C++17. The threshold profiles, costs and scenario names are in the accompanying code.
