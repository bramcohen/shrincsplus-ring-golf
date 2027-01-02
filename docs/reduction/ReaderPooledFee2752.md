# R.12.4–5 — sharing the installed fee across the population

Paper for RemainingReaderHypotheses in Uniform2752ReaderInputs2752
at f490388a8905af3ce8f8badea8637b0502dc5871. Field names, index
ranges and constants are measured by comparison with that source,
ReaderPath2752 and ReaderInstalledSuffixBill2752. The inequalities
and allocations below are exact rational calculations.

Use the same S, GD, Tf, actual runTrial, Keep, Active, Fits, issued
evidence, D0, M, A, Jx and baseline star₀, Kc₀, I₀ as the direct
assembly in ReaderInstalledSuffixBill2752. In particular I₀ is
Trial.I. Retain its hI_pop and hKb proofs for these baseline
values. This is a construction at the **outer** record, before
specializing its fee and transfer fields to the hit classifier.
Do not use installed_budget or assume the three fam witnesses.

## The two remaining scalar estimates for this part

Let Σ denote summation over the full grid of ω and the two halves,
including unusable rows. Write n = Q − 6, Ω = S.P.space n,
f = floorQ = 2^(-128), γ = readerGamma, g = 1 + 2^(-60), so
readerGamma' = gγ. Both f and γ are positive, the latter by
readerM > 0 and 24 readerM < 1 as in gamma_absorb.

For a feasible desk let fee be a nonnegative rational paid by
the corresponding suffix, zero on idle rows. Require

    r = fee − f (Jx + star₀) ≥ 0   pointwise.

Below this is automatic from #671 for the row-7 desk. Let C be
a sufficient condition for signal or suffixHit at every applicable
slot, such as the visible mark test of #670. Let U count the grid
points where O holds but C fails, with O the explicit predicate of
#670 at I₀. Thus on the installed winner rows this counts usable
Clear trials without I₀ and without the designated coverage.
Put

    R = Σ r
    D = Σ D0,   M₀ = Σ M,   A₀ = Σ A
    δ = R − D − g M₀ − A₀
    B = 6 n |Ω|.

The sufficient estimates are

    δ ≥ 0,                    U ≤ B + δ.

No pointwise comparison of hit indicators with small fees is
required. In particular the rate applied to M₀ above is g, since
the γ in eM cancels that in the budget. M is the installed middle
quantity, with its actual multiplicity, not a replacement by the
indicator of at least one hit.

## Nonnegative allocation and transfer

For R > 0 put v = r / R pointwise. For R = 0 put v = 0. Set

    H0 = D v,     Z = (M₀ / γ) v,     Hu = A₀ v,
    extra = (δ / f) v,
    star = star₀ + extra,
    Kc = Kc₀ + extra / 119808.

If R > 0, Σ v = 1. If R = 0 then r is identically zero and
D, M₀, A₀, δ are all zero by nonnegativity and the first estimate.
In both cases Σ H0 = D, γ Σ Z = M₀, Σ Hu = A₀ and f Σ extra = δ.
This proves eD, eM, eA and z0. For each grid point,

    H0 + readerGamma' Z + Hu + f extra
       = (D + g M₀ + A₀ + δ) v = r.

Adding f (Jx + star₀) proves budget. All added allocations are
nonnegative. star and Kc here are the rational allowances of the
outer record. Only star₀ counts actual padding. At each fixed ω
the increment to each side of hKb is exactly the sum of extra over
its half pairs. This preserves the separate inequality for every
ω, including unusable ones.

For fixed fee, D0, M, A, Jx and star constrained to be at least
star₀, δ ≥ 0 is also necessary for eD, eM, eA and budget. Sum
budget, substitute the three lower bounds, and subtract the
baseline terms. This calculation shows that the extra allowance
has maximum possible total δ/f under those constraints.

## Covering the residual

Put η = O ∧ C. Choose any subset of the U uncovered points of
cardinality min(U,B) and let L denote membership. Let I be I₀
or membership in the remaining uncovered points. These are finite
choices on the grid, not changes to the desk or its visibility.
The added points are disjoint from I₀. Their number is at most δ
by the second estimate. The original hI_pop right side increases by

    119808 f Σ (Kc − Kc₀) = f Σ extra = δ.

Hence hI_pop holds. The product of the half cardinalities cancels
f² in hL_pop, so the chosen L satisfies it. The original hIL
still implies the enlarged I. Keep hAct, issued, fits and the
bounds on D0, M, A, Jx unchanged. Any usable trial satisfying the
Keep, no-generation, no-input and replay premises is in I₀ or O,
and therefore in I or L or η. Use ([],0) for (xsA,yA) as in #670.
StepsOff follows by excluding these alternatives, and signal by
event_nil. For hη use C, and for idle use zero fee and the fact
that O requires usability while an absent tag excludes usability.

In particular the construction uses I only through its actual
outer obligations hIL, hI_pop and the descent premise. Applying
the previous constructor with I fixed definitionally to Trial.I
would not implement this allocation.

## Computing r for the uniform row-7 proposal

Take fee on a usable copy to be f times the cardinality of
row7FeeSet. Use row7_covers for the inequality to rateSum,
then cast_sum_le exactly as in the hfee proof of the direct
assembly. The mark part of row7_covers supplies hη at the same
desk. The active game ignores the fallback tag.

Under the replay hypotheses of #671 the fee positions partition
into padding, fresh Form, and row7FreeSet. Padding is unframed
and not Form. Form is unframed. Every other nonpadding fee
position is an unframed fresh non-Form ask. The padding count is
star₀ by drawStars. The fresh Form count is Jx since First has
priority in r6Kind, as in the equality proof inside installed_hJ.
Consequently

    r = f |row7FreeSet|.

Off usability both sides are taken as zero. The first scalar
estimate now asks for an aggregate upper bound on the three
weighted hit sums by this total. For example it suffices to
bound the three sums by sums over disjoint subsets of the free
positions at rates at most f, with the middle rate multiplied
by g before comparison. The opportunity subsets need not define
the desk's actions. The second estimate uses the actual visible
target sets and the weights of #671. It can use any certified
lower bound on δ.

This removes the need for a hit-dependent fee column in this
assembly. It does not prove the population hit estimates, the
visible target bound, the replay hypotheses, or the baseline
upper and launch suppliers. These remain gaps.
