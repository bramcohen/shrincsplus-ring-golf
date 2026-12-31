# Independent block sizes for the two area slopes

Use all sixty lanes of Uniform2754WorkerThreeD1Schedule2752. In
particular keep the short lanes needed when q exceeds L at 7 and 8.
The following is a replacement for the mixed A60 parent only.
No credit against A56 or T4. Prices relative to the historical
forecast remain estimates.

## Exact substitution

Fix L and one of X0,X2. Keep height, base, price, x, the fractional
scale bits and shift. Choose D in 1,…,16 satisfying the guards,
charge L+D−1, regenerate the unit bank and apply the forward proof
of AreaScalarCheck2752. This gives a LaneFact with C=N/2^(2 bits).
The parameters of LaneFact do not include D. Hence in laneCaps
choose the new X0 theorem at r=0 and the new X2 theorem at r≥2,
even if their D differ. Root one is absent by rateOne. This
argument also permits retaining any lane unchanged. Use a separate
anchor for each side at its own start. Take the reflected dot over
exactly 2049−L entries regardless of the last partial block.

For an unchanged multiplier a≥0 and caps C,C'≥0, suppose
C'≤ρC. Then aC'≤ρaC, and for integer words

    ⌈aC'⌉ ≤ ⌈ρ⌈aC⌉⌉ ≤ ρ⌈aC⌉+1.

This follows by monotonicity and the ceiling inequalities.
Use a including 2^384 and all root factors. For the historical
comparison before the final ceiling, group lengths by 7,8,≥9.
Take ρ the maximum of one and all new/old numerator ratios in
a group. Every nonnegative weighted sum on the old path is bounded
by ρ times its old value. The new minimum can only improve the
bound. The same inequality holds after taking the historical
maxima over loads, prices, paths or roots used in the forecast.
Keep the negligible final ceiling reserve of the original estimate
separate. The estimated incremental μG is bounded in that model by

    21.283 (ρ₇−1) + 8.372 (ρ₈−1) + 3.044 (ρ₉−1).

These coefficients round up the three historical group charges,
including both load ranges at 7. They depend on the original
estimates. Regenerate cell targets and certify the absolute bills
before spending this trade.

## Replay

Compile scripts/AreaScalar2752.cpp with C++17 optimization and
assertions. Run python3 -I -B docs/reduction/scripts/AreaStride2752.py
with its executable path and feed stdout to python3 -I -B
docs/reduction/scripts/AreaStrideChoice2752.py. SHA256 in order

    a4b1d08c3ce0defb6347bacb21c7f283f519c551ce6a8913657f7da8aec44a66
    f0d5daa5b666f5d56a41e0a8183c2734224f91c9e9fb7dae72ca42ce5c5c27e3

The sixty reference bills match AreaOutput2752. The 84 alternative
bills use work 85, w=work+10+shift, checked static bounds and
unit lengths. With shift≤32 the biased product fits in 128 bits
since the factor is at most 2^(shift+10) and the input below
2^85. A fee is below 2^95 and a prefix sums fewer than 2048 fees.
The final dot uses Python integers. The largest required read
width is recorded for each trial. **Keeping work 78 fails at
L=8,D=8 for both slopes**, which need 79. The scalar proof itself
uses unbounded naturals. The wider parameters avoid relying on a
false packed guard.

The second script uses exact integer ratios, ignoring the printed
float. At fixed group ratio ceiling take the highest saving per
lane among the sampled D satisfying the ceiling. Every attainable
maximum is a sampled ratio or one. Thus enumeration of those
thresholds suffices for this separable time model. Round ratios
up to millionths and total extra price to thousandths of a μG.

## Choices after A60

Pairs list D at X0 then X2. Keep D=16 for lengths 17 through 36.
The first two choices retain work 78 and 70 as applicable if
desired, subject to rerunning static checks. For simplicity the
replay widens every changed lane.

| Key | 7 | 8 | 9–16 | New total CPU s |
|---|---|---|---|---:|
| AS5 | 2,2 | 2,2 | 14,12 | 3561.183476 |
| AS30 | 3,3 | 4,3 | 16,14 | 3241.176274 |
| AS150 | 8,5 | 8,6 | 16,16 | 3002.752670 |

Keep the A60 setup reserve and charge the same live reads and rows
at the same rates as before. Allow 4000 B for dispatch, changes to
constants and proof wiring, no credit for fewer generated groups.
The three rows are alternatives. Arithmetic replay is stage 4,
timing is unmeasured and price depends on historical inputs.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.AS5 | 2 | astra-w17 | AreaStride2752 after A60 | +4.439 | +4000 | −340.897256 |
| 11.6.5 W17.AS30 | 2 | astra-w17 | AreaStride2752 after A60 | +28.690 | +4000 | −660.904458 |
| 11.6.5 W17.AS150 | 2 | astra-w17 | AreaStride2752 after A60 | +146.625 | +4000 | −899.328062 |
