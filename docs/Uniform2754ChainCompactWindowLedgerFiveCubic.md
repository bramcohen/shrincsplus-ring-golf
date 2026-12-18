# Direct arithmetic for five sites

These identities audit the arithmetic for size three. They start from the tabulated stop coefficients and prefix and continuation prices. The audit does not establish the physical assumptions behind those inputs, nor their rounding. File names below have prefix Uniform2754ChainCompactWindowLedger.

## A single polynomial

For t in {20,24,26,27,28}, let lag be the smallest nonnegative residue of −t modulo four. Among all 5,625 selected input rows the extra, e and minimum entries are zero and the auxiliary weights are (1,0,0,0). The remaining prices depend on the three initial counts B,C,D through ordinary falling factorials.

Rescale coefficient (i,j,l) by 2048^(i+j+l). Let X = x+y, A = 1+z, W = x at lag two and W = X otherwise. Let L be one at lag zero and zero otherwise. Then the resulting cubic in x,y,z is

    (A + 4X) (3A² + 30XA + 64X² + 2W(5A + 32X) + 2Lz(A + 6X)).

The variable x marks B, y marks C, z marks D. In particular t=26 distinguishes B from C. FiveCubic.py checks each of the 60 coefficients by comparing exact integers after rescaling the stored binary number. FiveCubic.csv is a positive grouped version indexed by (lag,n,l), with n=i+j.

## Only ten terms per site

Let Y=B+C. Let G=B at t=26 and G=Y otherwise. With (x)_n the falling factorial, replace the sum over i+j=n by

    base · (Y)_n + marked · G · (Y−1)_(n−1).

Use zero for the second term if n=0 or G=0. This follows by expanding the unmarked power X^n and counting ordered assignments into the disjoint union of B and C. For W X^(n−1), choose the first label from G, then the remainder without replacement. The check covers 13,950 choices of lag,n,l and nonnegative B,C with Y≤29. Each record needs only the ten n,l pairs with n+l≤3. Four of the five dates can additionally replace the entire count factor by (base+marked) · (Y)_n.

For a continuation row T[k,a,B,C,D] let H=q+1 and U=H−k−3. For each term set f=a+Y−n and d=D−l. Skip unless f,d≥0 and f+d≤U. The contribution before applying the common load weight is

    prefix[k,f] · T[k,a,B,C,D] · grouped · (D)_l · (U−f)_d / 2048^(n+D).

The denominator combines d free label draws with the original n+l. Multiply the complete sum by the ordinary width-load weight and the 1025/1024 enlargement once.

## Independent check of the stored inputs

FiveDyadic.py enumerates the sparse continuation rows directly. It uses the original ungrouped coefficients at t=26, a Vandermonde simplification for the others, and integer products with a common denominator throughout. It decodes the decimal prefix values as rationals and the stored continuation values as exact binary numbers. Across 375 final sites the largest discrepancy with the ordinary pack_join calculation is 1.78 × 10^−15 μG. Rounding each final site up to the next 10^−12 μG gives 341.797291548171 μG. This replaces the direct component in the gross sum if used. Do not add it on top.

After generating the input files for FiveC with Three.py, rerun these checks with new output paths.

    L=Uniform2754ChainCompactWindowLedger
    python3 -B ${L}FiveCubic.py "$out/cubic.csv"
    python3 -B ${L}FiveDyadic.py "$out/parts" "$out/dyadic.csv" {4..28}
    cmp "$out/cubic.csv" ${L}FiveCubic.csv
    cmp "$out/dyadic.csv" ${L}FiveDyadic.csv
