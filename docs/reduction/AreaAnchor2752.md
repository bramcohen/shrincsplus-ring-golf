# Separate the area block length from the unit lookup stride

Use the sixty scalar lanes of AreaScalarCheck2752. Keep its
prefix_ok theorem, including exact scalar ceilings. Use the
independent two-slope choices and historical relative price
comparison of AreaStride2752. Replace its menu, never add its
savings. This version includes all four short lanes.

## Removing the lookup restriction

Fix a positive external spacing d. For each stop y≤2048−L put

    a = y/d*d
    len = L+d−1

Assume 1≤L≤2048 and len·2^i≤2048 at each i<h. Then a≤y and
y+L≤a+len by the remainder bound. These give precisely blk of
areaBlockGenerated after casting. For each a use a Sweep with
L field len, Y0=a, **S=1 and D=1**, scale and coefficients as in
the original lane. NR is 2050 and the stride and bank conditions
of unitsAtDigit hold. Given the unchanged staticOK obligation
checked at len, for every 0<e<2048 that theorem at digit zero
gives the correct areaUnits at a. Indeed Y0+0·D=a. This proves
the fee premise of prefix_ok as in AreaScalarCheck, without an
assumption d≤16. There is no application of sweepFwdOK to a
packed sweep of spacing d.

Run the scalar table through min(2049−L,a+d) exclusive. Its
restriction through every assigned y proves the two side premises
with gaps L−1 and L. For each side FL or FR is indexed by a,
which fixes len and the terminal stop of the computation. Use
the integer dot product over exactly the requested stops, divided
by scale squared, for the last premise of areaBlockGenerated.
Conclude LaneFact and use laneCaps as in AreaStride.

To keep kernel operands short one may use D=16 internally with
the same S=1 and Y0=a. Now NR=130 and 16·130≤4098. The same
digit-zero proof applies, even if a is not a multiple of 16.
Factor the bank calculation out of the anchor loop. Its only
dependence on a is the subsequent choice of residue and offset
from (a+2049−e)%2049. Check that sharing survives reduction or
remeasure the per-row charge. Keep the static checks per lane.

## Exact replay

Build AreaScalar2752.cpp as in AreaStride2752. Run
python3 -I -B docs/reduction/scripts/AreaAnchor2752.py with the
executable path. Then run AreaStrideChoice2752.py with the two
stdout paths in order, original AreaStride first, AreaAnchor second.
The previous AreaStrideChoice stdin mode is unchanged. SHA256 for
the additional trial and combined choice outputs in order

    78a31d0fa9acb94fa7d222f0113786c333fca4aadcdc48f7494f4d354e62c1d7
    dc870cfa896f2b79a67a2cf075653e3e70cc1b8063efdd7848f232a6051baf88

The extra 504 bills use d from 18 through 48 on lengths 9 through
36. The guards use internal stride one. All 60 reference numerators
again match. At L=32 increasing d from 16 to 18 **reduces** both
numerators, by about 1.66% and 3.28%. Larger d need not cost more,
since the partitions are not nested. Keep one as the lower bound
on the group ratio in the choice search. The zero-budget option
changes only these two lanes and permits keeping the old caps by
transitivity. Other options require new cell targets. The selector
prints budget, saved CPU microseconds, extra thousandths of μG,
three ratio ceilings in millionths and the d lists in ascending
length and X0 then X2 order.

## Sensitivity against A60

Use the row and live-read charges unchanged, including 400 s
setup, and reserve 4000 B for dispatch plus 8000 B for lookup
and the altered coverage proof. Actual kernel rates remain open.
The 20 option gives 2279.337998 CPU s including the short lanes,
519.635478 below the A56 estimate that omitted them. Do not
transfer its historical price delta to a different parent.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.AN0 | 2 | astra-w17 | AreaAnchor2752 after A60 | 0 | +12000 | −12.324816 |
| 11.6.5 W17.AN5 | 2 | astra-w17 | AreaAnchor2752 after A60 | +4.898 | +12000 | −1042.279654 |
| 11.6.5 W17.AN20 | 2 | astra-w17 | AreaAnchor2752 after A60 | +19.962 | +12000 | −1622.742734 |
| 11.6.5 W17.AN50 | 2 | astra-w17 | AreaAnchor2752 after A60 | +49.860 | +12000 | −1902.563658 |
| 11.6.5 W17.AN100 | 2 | astra-w17 | AreaAnchor2752 after A60 | +98.958 | +12000 | −2156.504112 |
