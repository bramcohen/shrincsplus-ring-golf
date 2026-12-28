# Pricing all pooled schedules

**Historical calculation.** The marker factors shared through `three_grid_upper.lanes` use 1/1024 for grade zero. [The actual grade-zero charge](ThreeGridPooled.md) is 1/512. The old script is retained to reproduce these tables. Do not use their totals as upper certificates. The [slot pilot](ThreeGridSlots.md) uses the corrected factor.

This paper calculation uses sections 1 and 2 of [the pooled observation](ThreeGridPooled.md), including the previous changes to marker and departure prices. It keeps all four cold lanes. It covers rows 0 through 10 and the 72 active cells in each. No minimal-helper split is used. The result depends on the continuation. The explicit fallback below is far too expensive for rebooking.

Run `python3 -I -B docs/reduction/scripts/three_grid_pooled.py` with the same C++17 and GMP setup as [the wider calculation](ThreeGridMany.md). Without arguments this emits i,j,k,s,K,a,numerator,denominator before coloring, where K is centered and a is the number of active cold ordinary or inserted labels. The three named roles are separate. With an argument use one of the following.

* A CSV of unscaled nonnegative upper entries H,b,K,A,B,C,D,numerator,denominator with H=i+5, including required zeros. Each bound must apply uniformly to the corresponding heads.
* `--stop` for the explicit policy below.
* `--empty` for a diagnostic using only the empty-mask terms of [direct replay](ThreeGridEarly.md). This omits other terms and cannot certify an upper.

The output with a continuation gives i,j,k,booking,price,positive increase in ticks of 2⁻³² μG. Summary lines give row,index,total positive increases,residual after reserve and debits. The signed word sums are exact before rounding. Positive prefix products round up at 2⁻²⁴⁰ and the built-in continuations at 2⁻³²⁰. The fallback gives 5680572361241370 ticks at (10,27,0) against 9245999665 booked, and about 1.618·10²⁰ μG of summed positive increases across row 10. These are costs of a relaxed proof calculation. They give no lower bound on required spending.

The fallback totals in μG, rounded to nine significant digits, follow. Each original row total is below 61 μG, so summing positive increases gives the same figures at this precision.

| Row | Price (μG) |
|---:|---:|
| 0 | 2.63201154e+14 |
| 1 | 7.48709685e+15 |
| 2 | 7.86920642e+16 |
| 3 | 4.82766659e+17 |
| 4 | 2.05774429e+18 |
| 5 | 6.65594684e+18 |
| 6 | 1.73054334e+19 |
| 7 | 3.74986680e+19 |
| 8 | 6.94610582e+19 |
| 9 | 1.12534838e+20 |
| 10 | 1.61783635e+20 |

## Prefix calculation

Use t=j+1, b=4⌈t/4⌉, f=max(0,b−8), w=16·2^k. Start with i+4 labels. Use [the earlier path records](scripts/three_grid_path.py) and [marker geometry](ThreeGridUpper.md) with the following changes.

1. In each word keep aligned sends up to departure, a direct singleton or a new alignment from a doubled difference of ±1, and a singleton outer contact. The latter can serve as a free success before j. At and after j erase it. In the last word reject any free direct hit on either miss and forbid all corresponding ranked hits. Require the intervening passes only up to the restart failure, if present. The inserted label starts aligned at t. Its constrained first turn when visible has the usual match probability after averaging the independent target turn, since the other path bounds apply pointwise. Charge the carrier prefix by 1/(w·2^min(b,t+g)) with near generation g. Use joint rank inclusion-exclusion per word as in the wider calculation.
2. At every boundary before the last two words track live, untouched different-owner, recent exit and older exit counts. An exit at u leaves doubled difference ±2, ±3 or ±4. For the next eight steps the doubled magnitude is between 2 and 6·2⁸−2 before reduction and even after the first step. A new alias for entry is impossible in that interval. A recent exit therefore cannot reactivate in the next word. A later specified site costs at most 1/512 per prefix for distance at least nine. An untouched site at date r costs at most ceil(w·2^r/2049)/((w−1)·2^r), at most 1/1920 from r=7 onward. Retain the reach cutoff for aliases. In words starting at 12 or later multiply the old inactive nonblank bound by 4/15 for untouched labels. Multiply the untouched envelope by β=15/4 for older exits on reactivation. The earlier words already have sufficient rates wherever a return is possible.
3. Sample the three named roles at f as in the wider calculation. Only inactive inputs qualify. A recent exit allows a marker at h only if h−f+3≥9, at rate at most 1/512. Older records have at least h−f+4 steps. Apply the marker weights there. The far and middle records no longer split after their markers. If visible before b, their initial doubled differences have magnitudes 3, 5 or 7 and later differences move outward with no direct service before b. Outer contacts there are erased. Use active multipliers 1/1024 or 6/1024 according to generation, with idle one. Near uses idle 1/2 and active 2^g/512 by [the image bound](ThreeGridGone.md). Divide each named D multiplier by three.
4. For u untouched, z recent, o older remaining names use

       (1+X+Y)^u (1+βY)^z (1+βX+βY)^o.

   X chooses a nonblank first word, Y a nonblank second word or an active blank. Divide the coefficient of X^a Y^r by choose(u+z+o−a,r) since the later choice of second-word and active blank labels restores that factor. With only one word keep a=0. Live labels continue in the record law. Any recorded final exit contributes idle one and active at most 1/512 per prefix by the pooled last-site credits. A blank cold label has a single active peak bounded by the larger of the untouched site rate at b and 1/1920, before any β. A blank hot label needs a final alignment from the preceding alias with one forced turn. Use half the untouched alias envelope at b−1, capped before halving at 1/1920 where reachable. For b=4 even w=64 cannot reach that alias.

## Extra names and colors

For restart e>0 with an extra of generation a, write h=t+e+a. Its difference from the target at h has circular distance at least 769 by orienting the restart miss to zero and subtracting the target suffix of length a in the marker formula (a≤8−e). A previous exit v must have h−v≥9, since an exit followed by at most eight steps reaches at most 3·256−1. If h<b, the initial doubled difference has odd magnitude between 3 and 7 for the visible generations (a≤1), and in the remaining at most two steps no direct service or alignment is possible. If h≥b, alignment at b cannot reach the marker in at most eight steps. Thus the extra is cold, with no further split after the marker. For an untouched input the script checks the site rate at h is at most 1/512 for every eligible atom.

For an idle name charge the fraction times 1/512. For an active name the marker rate relative to the ordinary active envelope is bounded by

    fraction · (3·2^a/1024) · 2^max(b−h,0).

Indeed a recorded exit has already paid 1/512. For an untouched blank the dyadic ceiling rate is nonincreasing and can grow by at most two per step backwards. For a blank with an earlier exit the β multiplier already supplies 1/512. Sum over eligible atoms and multiply the respective charges by the idle and active cold counts. Counting the inserted name too only enlarges the bound. No-extra atoms use their ordinary scalar once.

For a total of a active cold names and a fixed named-role allocation m, a weak composition u of a gives multiplicity a!/∏uᵢ!. Multiplying by the census factorials leaves a!∏(uᵢ+mᵢ)!/uᵢ!. The script folds this against the unscaled continuation. Ordered role multiplicity, weight, unit cap and grant are included as in the wider calculation.

## A feasible immediate stop

For [Menu](../../src/Uniform2754ChainThreeCatalog.lean) use waveAtValid with q=i+5 and the constant policy some 0. The [quota](../../src/Uniform2754ChainRepairQuota.lean) is at most 512 and cut is 7 or 8. First-band capacity per unit is 2⁸−2^(9−cut)≥252, so q≥5 suffices for feasibility. The first stop returns zero. Strictness rules out the direct record and the [schema](../../src/Uniform2754ChainRepairPhysicalSchema.lean) rules out a nonempty ordered prefix, which would require a missed stop. The remaining record has band one, full quota, zero packet length and unchanged available set. No visits or grades are added. Each hole contributes unit charge and the marker set stays empty.

Fix the incoming lane assignment. The centered inputs occupy initial slots and the fresh inputs occupy joins, send or visit slots, with other slots dark. For a run vector and a rank-hole mask the forced hole records fix the layout. The fresh set is the incoming A set intersected with participants. Thus the sizes, weights and anonymous strip are fixed even if several next choices realize it. In [BinBound](../../src/Uniform2754HighLoadCarrierSupply.lean) this counts at most once. Summing rankMass over masks costs at most one per vector since it averages the indicators of a single holesRow. For k centers and a fresh slots take

    R(k,a,i) = [X^i] (15+X)^k (81+15X)^a / 16^(k+a).

The [run lists](../../src/Uniform2754ChainRepairLayers.lean) give the first factor per center by splitting on survival. For a fresh label four visits and four sends at half weight plus the joining paths give total six, of which 15/16 survives. Dark slots contribute one. Hence R bounds the bin of shape (k,a,i,0,0,0), and all other marker shapes vanish. There is no fresh factorial divisor here. This policy pays even when slots are unfilled.

Use the [rolling recurrence](../../src/Uniform2754HighSourceRollingRecurrence.lean) with this constant marker monomial as in section 4 of the early calculation. All reachable loads stay within the incoming load, so total degree 15 suffices. In particular T at b=28 vanishes for D>0 and otherwise equals the sum over i,r,v,s of

    R(K,A,i) R(i,B,v) choose(K+A−i,r) choose(i+B−v,s)
      · (C+r+s)! / (C! 512^r 256^s) · endTable(v,C+r+s).

Here r and s count returns from the two successive departures. The factorial ratio telescopes. Only terminal states (v,0,h,0,0) enter, and endTable(v,h) already divides by h!.

## Terminal check

[The stop script](scripts/three_grid_stop.py) computes max(0,[table8](../../src/Alias29PinAllTable.lean))/h!. For each terminal word choose j of h fresh labels, multiply the centered and fresh clear polynomials at each target rank, and average. Group unsigned masks by cardinality and retain survivor degree. This gives the two nested moment sums. The packed integer lanes cannot carry since each coefficient is bounded by 16 times the denominator times 6^j. Alternating the five mask totals recovers the direct clear calculation times j!, checked for every input.

For d total masked dates, i survivors and l unused labels the final reward is

    Σ_{b≤min(l,4)} choose(l,b) Δ^d F_{l−b}(0) b! guard(i,b),
    F_n(t) = n! [X^n] (Σ_{r=1}^n endCount(r) X^r)^t.

This expands [grade8](../../src/Alias29PinAllMasks.lean) using the forward difference at zero. The direct guard already sums over the centered choices and divides by b!. Binomial inversion of b! guard(i,b), scaled by 1020^(1+i+b), reproduces all 15 [invoice](../../src/Alias29PinAllInvoice.lean) entries with i+b≤4. Differences are computed exactly before any outward rounding.
