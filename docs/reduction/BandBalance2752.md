# Allowances for retained and joint charges at 2,752 bytes

Paper interface at `3f1d23f398`. Use the band allocation of
[security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean).
For F ≤ 1064.02, J ≤ 2503.3 and L ≤ 1144 the sum is at most 4711.32,
within 4711.5. The 0.123 fee belongs in the retained inequality
Σ retainedAt ≤ F + 0.123. This note uses the same remaining inputs
as [EndToEnd2752](EndToEnd2752.md). The older cap J ≤ 2135.5 there
does not follow from the band calculation.

## 1. Retained

Take [WarmCharge2752](WarmCharge2752.md) and
[its input list](WarmInputs2752.md) on the repaired guide. For
[four_total_of_delta_at](../../src/Uniform2752ChainWarmFour.lean)
use Current, delta zero through load 3, the witnesses at 2^500 for
loads 4 through 28 and the signed sum S = 27239333728 / 10^9.
Take T = 103713903664 / 10^9 by the **natural** deck route in
[RetainedTerminal2752 §1](RetainedTerminal2752.md#1-result-and-interfaces),
using measuredBound and joinedBound and the walk estimates. This avoids
converting back to the charged deck. Thus

    10^6 · tableCost (posted (netComputed guide) 26)
      ≤ 931674851055 / 10^9 + S + T = 1062.628088447.

Apply [retain_of_table](../../src/Uniform2752TopInputsComposed.lean)
at this F. The separate older direct ceiling 951.624 is unnecessary.
The numerical witnesses, terminal estimates and common repaired
definitions are hypotheses for this application.

## 2. Joint and its spare allowance

For width index k, load q and selected band c write D = (16·2^k)^q 2^200,
X = numerator k q c and t = ticks k q c. The selected plan has
[checkTicks and total](../../src/Uniform2752InteriorBandTicks.lean),
giving W k q · (X/D) ≤ t and a sum including spill of at most
N = 2530580843. The remaining objects in
[Bands.joint_of_route](../../src/Uniform2752InteriorBandRoute.lean)
are a nonnegative schedule, coverage of interiorD ∧ Helpers.A and a
bound on the mean of the schedule for each selected band.

**Uniform relaxation.** It suffices to bound that mean by αX/D
for α = 1037/1000. Indeed supply αX and αt as the two rational
functions to joint_of_route. For each band multiply checkTicks by α
and reassociate. For each active row with spill s,

    s + Σ αt ≤ α(s + Σ t)

by s ≥ 0 and α ≥ 1. The inactive terms are zero. Sum and apply total.
Hence 2^20 · totalCost exactRows ≤ αN and

    2503.3 − αN/2^20 = 687966609 / 1048576000 > 0.

This uses the existing fixed plan, its predecessor function and all
its original tick checks. At X = 0 the multiplicative relaxation still
requires a zero mean.

**Additive alternative.** Instead allow mean ≤ (X+E)/D with E ≥ 0
per band. Take additional ticks b ≥ W k q · (E/D), b ≥ 0. Supply X+E
and t+b, distributing multiplication over the two terms in checkTicks.
It suffices that the sum of b over active bands is at most

    floor(2503.3 · 2^20) − N = 94319457.

This works also for a small nonzero error at X = 0. One can mix
the two rules if the total extra ticks stay within this allowance.
Neither rule grants unrestricted slack independently to every band.

For the [path implementation](../../src/Uniform2752InteriorBandSchedule.lean)
supply PathsAt with valid keys at nonzero mass, nonnegative masses and
total mass at least one on the covered draws. PathsAt.nonneg and
PathsAt.dom then give the first two schedule properties. For the mean
use PathsAt.compare with per-path prices and the relaxed price sum.
Equivalently use [sound_of_paths](../../src/Uniform2752InteriorBandAssembly.lean)
and replace the final integer comparison on the kernel value by
1000 · value ≤ 1037 · X in the uniform case. Divide by 1000 D > 0
and compose with Sound. This changes the last implication in Sound.hX.
The original Certified and joint_of_kernel still ask for value ≤ X.
The path coverage, mean bounds and kernel comparisons require their
own proofs.

## 3. Reallocating to retained instead

If the unscaled band bounds hold, grid_bound gives J ≤ 2413.35.
Then F ≤ 1154.15 suffices at L ≤ 1144 since the three caps add to
4711.5 exactly. To use this option apply
[hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean) directly
in the final application of security_images2752_rankStep with the
same sheet as security_inputs_bands. Its separate hF argument would
otherwise restrict F to 1064.02. Relative to the paper F in §1 the
unscaled allowance is over 91.521 µG. This is an alternative use of
the same margin as §2.

[Exact arithmetic check](scripts/BandBalance2752.py) verifies the
figures, conditional on the input bounds.
