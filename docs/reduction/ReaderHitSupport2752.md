# R.13.6 — installed mass transfer forces all three hit sets empty

Audit of ReaderRemaining44_45_2752 §4.2. Definitions measured by
inspection of a26965a5ae, ReaderInstalledLiveFees2752,
ReaderInstalledSuffixBill2752, ReaderResidual2752 and ReaderLiveFees2752.
Constants from Uniform2752FinalPExtMeterRates, Alt131, Uniform2754Menu
and ReaderPath2752. Bounds below are exact. Paper only.

## What survives

Use the installed fields at N = Q - 6. On a usable exterior,
installed_hD0 and installed_hA unfold the corresponding indicators.
For installed_hM first use hgate at both halves to identify M and hid
and hΔ for the service, then ind_hitMid_le_middleCount. installed_hJ
counts First because it has priority. r6_star_le uses exclusion of
First at starQuery and hΔ. installed_budget uses this and r6_kind_row
in budget_of_kinds. On unusable exteriors all installed amounts vanish.
These hit bounds and the pointwise budget are already supplied in
the inspected source. They are separate from the mass inequalities.

## Converse bounds

Abbreviate installed fields by their suffixes. Keep hΔ and hgate.
At every exterior and half pair,

    Z ≤ M
    Hu ≤ (N * rateP0) * A
    H0 ≤ (N * Alt131.c) * D0.

For Z expand kindCount as the sum of indicators at the N indices.
Each .middle implies HitMid by splitting r6Kind, regardless of earlier
priority tests. Use hitMid_iff_mid after the same rewrites as installed_hM.
This embeds the summands directly into drawMids with its True flag.
No bound on the number of hits per run is needed.

For Hu the .upperI count is zero by case splitting. Every .upperS
requires HitUp and so contributes at most rateP0 times the indicator
of existence anywhere in the run. For H0, .guard is absent. Each
.deep implies DeepEvent, the left disjunct of HitDQ, and each .low
requires HitDQ. At a given index at most one of the two kinds occurs.
Its contribution is at most max(Menu.m, floorQ) ≤ Alt131.c. For the
first comparison use ceil(2^64/131) ≤ 2^64/131 + 1 and for the second
use the same floorQ inequality as ActionRate.valid_of_grouped.
Sum over the indices. The zero exterior case is immediate throughout.

By hi, N ≤ 2^127. In particular

    N * rateP0 ≤ 2^127 / (131 * 2^121 - 33) < 1
    N * Alt131.c ≤ 128 / 131 + 1 / 2^52 < 1.

Also readerM ≤ 1/(131 * 2^121) + 1/2^185 < 1/25, so
0 ≤ readerGamma = readerM / (1 - 24 * readerM) < 1.

## Consequence for the actual supplier fields

Sum over the entire finite product of exteriors and halves. With eM
one gets sum M ≤ readerGamma * sum Z ≤ readerGamma * sum M.
Likewise eA gives sum A ≤ N * rateP0 * sum A and eD gives
sum D0 ≤ N * Alt131.c * sum D0. Nonnegativity forces every
summand on each left side to vanish. Conversely if HitMid, HitUp and
HitDQ never occur at usable indices, all six fields vanish and the
three inequalities hold. For the middle direction use hitMid_iff_mid
backwards and hgate, hΔ. Each separate equivalence holds independently.

Consequently any single usable hit in any of the three families rules
out the corresponding famM, famA or famD field by the existing
eM_of_fibre_hits, eA_of_fibre_hits or eD_of_fibre_hits theorem.
This is a necessary obstruction regardless of how one factors the
sample space. It does not assert existence of a usable hit for any
particular installed adversary. Removing the unusable summands is
valid. Reindexing the survivors cannot prove the claimed transfer
in the presence of even one such hit.

For a repair classify eligible tests **before** checking the protected
value, including tests which miss. Prove cover, stability and the hit
count separately on those fibers. Recheck the new kind priority,
the fee comparison and the budget together. Keeping the old right
sides while changing only the fiber equivalence cannot suffice.
The installed hit existence question and that replacement are open.
