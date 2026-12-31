# Direct forward certificate from scalar prefix sums

Use AreaOutput2752's scalar producer as the proof computation itself.
Keep the static unit-bank checks, lane assumptions, layer bounds, actual
bill comparisons and final dot products. Replace the argument through
packed cost digits with a proof of FwdOK on unbounded naturals. This
is an alternative to AreaWitnessMix, AreaVariableWidth, AreaUnitRuns
and packed Sweep.check, including any separate output generator.

## The forward induction

Fix a side s of type Fwd.Sweep in the scope of IncompleteAreaForwardSide,
a group k, digit b < s.S and good parameters G : Sw.Good s. Put
p = s.side k and a = p.Y0 + b*p.D. For 0<e<2048 put

    U e = Wide.digit p.w b (p.unitsAt e)
    K e = (p.coef e).1 + (p.coef e).2 * U e
    fee e x = (K e*x + (2^p.shift-1)) / 2^p.shift
    c e = SideEval.start e - p.g

Use zero for fee at e=0. The following interface uses the existing
Backward definitions.

    theorem prefix_ok (F : ℕ → ℕ → ℕ) (g scale y : ℕ)
        (price step : ℕ → ℕ → ℕ)
        (dom : ∀ e, 0 < e → e ≤ y → ∀ x, price e x ≤ step e x)
        (rows : ∀ e r, r < e → e ≤ y → g + r ≥ SideEval.start e →
          F e r = step e (fwdIn F g scale r e)) :
        FwdOK price F g y scale

Given r<e and the start inequality, use rows with commutativity and
apply dom at the same fwdIn. Instantiate price by areaFee at a and
step by fee. For dom use goodMk, the staticOK check on p and
unitsAtDigit, decodeSEq, baseSEq and feeRound as at the end of
sweepFwdOK in IncompleteAreaForwardSweepOK. In the active branch
multiply out K e*x, applying feeRound with reflexive input comparison.
The inactive branch has price zero. There is no masked division, hence
no packed-product carry or work-width premise. Row zero needs no unit.
The static unit bank still requires all its original digit-size premises.

For fixed a run to T=min(2049−L,a+D), exclusive. Use gap L−1 on the
left, L on the right. At step e append row e and preserve every earlier
row. The specification of stored row r at a cut d≤r is

    P r d = ∑ i ∈ Finset.range d, F r i.

For each row r set F r i to zero outside c r ≤ i < r. For e, visit
r in [c e,e) with r=0 or c r<c e, in increasing order. Write

    F e r = fee e (P r (c e) + if r=0 then p.scale else 0).

Set omitted entries to zero. Every read has c e≤r<e. The condition
i+p.g < start e is exactly i<c e. Thus the input is fwdIn by
the prefix invariant and restricting the sum. At a skipped r in the
interval, r≠0 and c e≤c r, so that prefix and the seed are both zero
and fee e 0 = 0. This proves rows even on the skipped indices. Store
prefixes starting with zero, adding each written value once, to prove
the invariant by induction on the cut. Use zero at all cuts through
c r, and index the stored cumulative array at d−c r above it. Fill
omitted positions by copying the preceding prefix or index by the
number of live predecessors below d. Precompute those read indices
per gap. The support list is exactly AreaSweepSuffix2752's gather
support, independently checked by enumeration in the driver.
Later appends cannot affect the row equation.

Output seed plus P y y for a≤y<T. This equals fwdOut by definition.
For each y≤2048−L use a=y/D*D, k=y/D/S, b=y/D%S. Division gives
a=p.Y0+b*p.D, a≤y<T and b<S. Reuse this one table for every stop
of the anchor. Apply prefix_ok to its restriction through y. Substitute
these left and right conjunctions for sideAt in areaSweepGenerated
and invoke areaBlockGenerated there with the scalar tables. Compute
the dot once by zipping the increasing left outputs with the reversed
right outputs. The matching right stop is 2048−L−y. The same old
numeric bound N is required. Retain even the last clipped group.

## Evidence and risk

The actual mixed 60 scalar bill digest at AreaOutput2752 is
a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1.
That replay uses dense prefixes and verifies the old guards. The proof
above explains why omitting zero reads and clipping to required stops
preserve the result. No equivalent bill replay is claimed for regular
56. Its timing is a separate what-if under its original pricing.

Run python3 -I -B docs/reduction/scripts/AreaScalarCheck2752.py.
Digest 759a15ea957d7320d662ebd91246b5f28850ec4ff669f68dd46d3a1a0a28ed62.
Mixed uses 27074244 rows and 493432642 live reads. Regular 56 at D16
uses 14597528 rows and 351170486 live reads. Charge two passes of
10 μs per row plus 3 μs per live read including lookup, product,
shift and prefix. Reserve another 400 CPU s for setup, static checks,
table construction and glue. These rates are unmeasured. At 5 μs
per read the totals including reserve become 5875.81130 and
4203.65542 respectively. Test both short and long lanes before
adoption. Repeated evaluation of shared arrays or unit banks could
erase the entire saving. Use one array fold per anchor, with a shared
bank per template. Keep only the output slice after each fold.
Allow 95000 B for generation and 45000 B for scalar correctness,
support and integration. No source credit for deleting existing code.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.A56 | 3 | astra-w17 | AreaScalarCheck2752 2798.973476 vs 5278.69 after T4 | 0 | +140000 | −2479.716524 |
| 11.6.5 W17.A60 | 3 | astra-w17 | AreaScalarCheck2752 3902.080732 vs mixed 8127.552 | 0 | +140000 | −4225.471268 |

Choose at most one. For TR1 without T4 the A56 delta is −3284.556524
against 6083.53. The after-T4 comparison retains its source allowance
conservatively. Neither variant credits avoiding the separate witness
supplier or changes its parent's μG. Neither buys a change in D.
