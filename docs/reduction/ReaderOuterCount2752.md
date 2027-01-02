# R.12.4–5 and R.13.3 — exact outer count with nonnegative allowances

Paper at f490388a8905af3ce8f8badea8637b0502dc5871. Constants and field
types measured from Uniform2752ReaderInputs2752, ReaderPath2752 and
ReaderInstalledWalkGates2752. Counts and inequalities are exact.
This strengthens #673 at the outer record. It avoids assuming the
three fibre suppliers or the original launch and star estimates.

## Fixed data and two tests

Keep the installed GD, Tf, trial, hΔ, hgate, issued evidence, score
bound and scan of the direct assembly. Fix fee and η satisfying idle,
hfee and hη. Take η to include every desired covered copy, e.g. the
signal or visible hit of #685. Sum over the entire grid of ω and both
halves, with W = 2^256 half pairs and N = |Ω| before halves. Write

    f = 2^(-128),  g = 1 + 2^(-60),  k = 119808,
    B = 6 (Q−6) N,
    E = N W / 2^1500 + f · 3115008 · 2^40 · W · (# unusable ω).

Put J₀(ω) equal to the left side of hJ on usable ω and zero
otherwise. Suppose r = fee − f J₀ ≥ 0 pointwise, automatic for
the route costs of #685 under #671. Write R = Σ r.

Let D,M,A be the grid sums of the three left sides of hD0,hM,hA,
extended by zero on unusable points. In particular M counts one
per grid point with at least one middle hit. Each of the three
predicates ignores the halves, so equivalently count usable ω
with the respective hit and multiply by W. Write

    H = D + g M + A.

Let I₀ be Trial.I restricted to usable points, and P its cardinality.
Let U count usable points outside I₀ with Trial.Clear, agreement
through Q−6 and ¬η. In this notation the tests are

    H ≤ R,
    H + P + max(0,U−B) ≤ R + E + k f M.                 (1)

Use rational subtraction in these formulas. Equivalently the second
test charges middle hits at g−k f, which is strictly greater than
one. Padding remains in R. It is not subtracted a second time.

These are necessary and sufficient for the remaining fields of
RemainingReaderHypotheses with this fixed data and nonnegative star.
The construction also has nonnegative H0, Hu and Kc. The first
inequality is not claimed necessary if arbitrary negative star is
allowed. The second is necessary even in that case.

## Minimal launch event

On usable points score equals ind Trial.Keep: use the equality
inside installedScore_le_keep, including its last-table extensionality.
Thus any Keep satisfying hX contains Trial.Keep. Also by hAct
the chosen Active implies Trial.Active.

For a point of I₀, unpack First at witness i. There is an inactive
sign at i for the chosen Active as well. Take the least j ≤ i at
which a sign is inactive for this choice. All preceding signs are
active and agreement at j follows from First. Clear supplies
absence of generation and all input events, hence absence before j.
The fits field applied with the enlarged Keep gives Fits j. This
is ILaunch by ReaderSupply2752. Use hIL to put the point in I.
Here and below, identify grid predicates with the trial ones by
hΔ and hgate as in ReaderInstalledSuffixBill2752.

Every point counted by U must lie in I or L. Otherwise apply so
with constant weight one, both fixed false alternatives excluded
and η false. The resulting StepsAt gives the event by event_of_Steps,
contradicting signal. This uses the same list and answer as so.
Since L has size at most B by hL_pop and U excludes I₀, we obtain

    |I| ≥ P + max(0,U−B).

Conversely use Trial.Keep, Trial.Active and Trial.Fits, with
installedFits and installedHIL. Take L to contain min(U,B)
of the U points and I to be I₀ together with the unselected ones.
The number B is integral because W f² = 1. This attains the bound.
Use the empty list and zero for xsA,yA. The premises of so are
inconsistent by construction, and signal follows from event_nil.
No launch predicate needs to be evaluated off usability.

## Eliminating all fee allocations

For necessity denote by D',M',A' the sums of the chosen fields
D0,M,A. They dominate D,M,A by nonnegativity and the hit fields.
Summing budget and applying eD,eM,eA and Jx ≥ J₀ gives

    D' + g M' + A' + f Σ star ≤ R.

Here readerGamma' = g readerGamma. Nonnegative star gives the first
test. Combining hI_pop with the sum of hKb gives

    |I| ≤ E + f Σ star + k f M'.

Add and use g−k f > 0 (since k < 2^68). Decreasing all three
primed sums to their lower bounds proves the second test. Thus
increasing M to pay for launches cannot improve the combined test.

For sufficiency take D0,M,A pointwise to be the indicated extended
indicators, Jx = J₀, and the events just constructed. Set v = r/R
if R > 0 and zero otherwise. With γ = readerGamma > 0 set

    H0 = D v,   Z = (M / γ) v,   Hu = A v,
    star = ((R−H)/f) v,
    Kc = star/k + M_field + (3115008 · 2^40 / k) ind (¬usable).

Here M_field is the pointwise middle indicator, not the grid sum.
When R > 0 the weights sum to one. When R = 0 all the terms
D,M,A,R−H and all r vanish so the same sum identities hold.
Thus eD,eM,eA hold with equality, budget holds pointwise with
equality and hKb holds at equality for each ω. In hI_pop the
right side becomes E + R−H + k f M, which suffices by (1).
This proves the claim with no separate middle multiplicity or
star count estimate.

## Use with visible choices

For the exhaustive family of #671 and #685, fix rows. Compute U
by assigning weight to a nonsignalling clause equal to the number
of usable half pairs outside I₀ with Clear and agreement. Ignore
the η test in forming this weight. Use the affordable clauses
Jᵢ(r) of #685 and take η exactly signal or visible hit. Thus U
is the missed weight. At fixed rows apply the assignment and
truncation argument of #674 with the bound

    U ≤ B + R + E + k f M − H − P,

also requiring H ≤ R and P ≤ R + E + k f M − H. These conditions
include empty clauses. They do not assume that every alarm on a
half pair is visible. Proving the actual population inequalities
is still a gap, as are the fixed installation inputs in Lean.

## Removing the sign restriction for the literal outer record

For the actual RemainingReaderHypotheses at bundle E 1aac672a7d there
is a shorter exact criterion. Measured by reading the fields of
Uniform2752ReaderInputs2752 and their use in boundsOpenOfInputs, there
is no nonnegativity field for star or Kc. These are rational terms in
the inequalities. They need not equal cardinalities. Retain all the
fixed data above but drop both the sign restriction on star and the
assumption r ≥ 0. **Only the second inequality of (1) is needed.**
The fixed desk choice in ReaderReprice2752 is permitted here.

For necessity use the same two summed inequalities above. Neither uses
a sign for star in the combined test. For sufficiency use the same
minimal events and pointwise hit indicators, with no weighting. Write
d,m,a for the three indicators at a grid point, t for ind (¬usable)
and c for 3115008 · 2^40. Assign

    H0 = d,     Z = m / γ,    Hu = a,
    star = (fee − f J₀ − d − g m − a) / f,
    Kc = (star + c t) / k + m.

Both denominators f and γ are strictly positive by the definitions
in Windows93 and ReaderPath2752, and k = 119808. In particular Z ≥ 0.
Then eD, eM and eA are equalities term by term after multiplication,
and budget is exact since readerGamma' = g γ. Multiply the last line
by k and sum over both halves at fixed ω to obtain hKb with equality.
The hI_pop allowance is precisely

    N W / 2^1500 + k f Σ Kc = E + R − D − (g − k f) M − A.

This proves sufficiency even for an empty grid or R ≤ 0. A negative
star on a hit is fully charged back against this last allowance.
There is no extra source of budget. This argument is specific to
the signed fields in the outer record and does not construct the
nonnegative counts of the more restrictive intermediate interfaces.

Consequently the fixed-row assignment test at the end of the previous
section works with the single bound on U and the bound on P there,
without the H ≤ R test. Proving that bound and the physical inputs
remains necessary.
