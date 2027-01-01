# R.13.8.1 — From population bounds to the reader grid

Measured by source inspection at a26965a5ae, with the generic declaration
also checked on main at 4a2c141359. All coefficients below are exact
from the statements and rational arithmetic. No build or resource estimate.

## Conditional argument

Use the hypotheses of `ReaderPopulation2752.lean`'s
`gridBounds_of_place_pop`. Write H = 2^128, f = floorQ = 1/H,
N = Q − 6 (natural subtraction), B = |Ω₀| H², ε = lostMass F Tg,
and U = |{ω ∣ ¬Us ω}|. Write S for summation over the entire grid
(ω,a,s), and brackets for indicators. The count input gives U = ε |Ω₀|.
Copy count and source unchanged to `GridBounds`.

On unusable blocks charge at most U H² by x1. On usable blocks apply hX.
For the resulting Keep indicators use `reader_pay` as in
`ReaderGridPPop2752` and `ReaderPathPop2752`. The gate equalities
hΔ and hk give coupled_gridP. Last writer and fits give signSplitKG_launch,
then hIL enlarges the launch event to I. StepsOff and signal give
descentK_reader. Apply cnt_four and the three hit majorants for the
input-event bound. Extend the nonnegative indicator and hit charges to
the full grid. Bound the usable state counts by hJ and extend by j0.
With the residual indicator bounded by [I]+[L], this gives

    S X ≤ U H² + H Σω Jx(ω) + S(D0+M+A) + S[η] + S[I] + S[L].

Sum hKb over ω and multiply by f. Substitution in hI_pop gives

    S[I] ≤ B/2^1500 + f S(star) + 119808 f S M
           + 3115008 · 2^40 f H² U.

Here the unusable indicator occurs once per block. Its coefficient
already includes H². Substitute H² U = B ε. Use hL_pop once for
S[L] ≤ B · 6 N f². Neither estimate requires a bound on every block
separately for the corresponding event.

Combine both M terms before applying eM. Since S Z ≥ 0 and
119808 f ≤ 2^(-60), gamma_absorb gives

    (1 + 119808 f) S M ≤ (1 + 119808 f) readerGamma S Z
                       ≤ readerGamma' S Z.

Use eD and eA for S D0 and S A. Summing the pointwise budget absorbs
the remaining charges into S fee because H² f = H for the Jx term.
Consequently

    S X ≤ U H² + S(fee + [η])
          + B (2^(-1500) + 3115008 · 2^40 f ε) + B · 6 N f².

This is the path field. In Lean the entire calculation is available
as `installedPath2752_place_pop` with T = fee and hε = count.
Unfold launchDelta. Normalization and use of source happen later
in `Uniform2752ReaderGrid.grid_path` (file and theorem).

## Integration gaps

At a26965a5ae see `ReaderPopGate47_2752.lean`,
`gridBounds_of_installedDraw`, for the draw specialization. That file
is absent from main at 4a2c141359. The generic theorem by itself supplies
none of the installed hypotheses. In particular the aggregate comparisons
eD, eM, eA need independent proofs (see #607), and the expanded carrier
must retain its spare in the population argument (see #624). Count and
source also require witnesses for the same grid. No closed installed
certificate follows from this calculation.
