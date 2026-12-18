# Date-12 overflow without a terminal table

The [exact scalar check](Uniform2754ChainMixedFixTerminal.py) gives **24,673,745,945 / 2⁶⁰ < 2⁻²⁵** for the [EndReview](Uniform2754ChainRepairPhysicalEndReview.md) condition. This suffices at every population through 77 with no change to the omission debit. It uses two ordinary words of degrees through ten, no terminal binary and no floating arithmetic in the comparisons. The result uses the ordinary word law and the guard invoice. [Lean now proves the scalar bound](Uniform2754ChainScalarProofComplete.lean) for the physical table and its center mixture. Applying this factor inside the full omission debit remains separate.

## Conditional use

At the date-12 test, fix the target and helper data through date 12 only. The qualifier event is determined there by [PhysicalPositive](Uniform2754ChainRepairPhysicalPositive.md). Forget any later restrictions, apart from the necessary terminal success. For each fixed future target path and first prescribed helper position at or after 36 there are at least 24 free helper bits, so the point fee is at most 1/2048. A helper's subsequent uses retain the ordinary terminal continuation. The yet-unopened ranks are fresh and independent. Apply the positive assignment bound before dropping avoidance restrictions. The k initial centers are unordered, and h additional owners are assigned in order. Thus the terminal conditional probability averaged over the fresh data is bounded by

    sum over k+h≤q of T[k,h] (q)↓(k+h) / (k! 2048^(k+h)).

T is the ordered coefficient of [the common suffix identity](Uniform2754ChainRepairPhysicalBulkTable.md), so T[k,h]/h! is the coefficient of degree h in the twice-transferred guard. No additional h! occurs here. The overflow selects the real labels before any synthetic trajectory. Multiply this upper by the qualifier probability once, before any cover selection. The same proof covers every promoted D1 endpoint through q=77. At D2 physical load q≤28 a 29-real-label event is empty, including when a later upper sum introduces an extra carrier.

## One point evaluation

Put x=77/2048. Bound the falling factorial by 77^(k+h) and collect powers x^k/k! for initial centers and x^h for new owners. All physical coefficients are nonnegative. Enlarge the sums for layouts and guard variables when necessary. The [layout series](../src/Alias29PinAllScalar.lean) at x is at most

    x+x²+3x³+8x⁴+27x⁵+84x⁶+(280000/1048576)(4x)⁷/(1−4x) < 1/25.

Pay r=1/25 for each deficient coordinate. The guard value from [invoice](../src/Alias29PinAllInvoice.lean) at i centers is

    F_i = sum over a+b≤4 of choose(i,a) invoice(a,b) x^b / (1020^(1+a+b) b!).

For each of the two ordinary words let L[k,i] be the sum over j new owners with k+j≤10 of x^j/j! times the exact direct weight of i survivors, counting each outcome with r to the number of deficiencies. If n=k+j₁+j₂≤10, where k is the initial count and j₁,j₂ are fresh roles in the two words, then both L steps are present because the first survivor count is at most k+j₁. Therefore all terms with n≤10 are bounded by

    sum over k≤10 of x^k/k! (L L F)_k ≤ 22,924,076,604 / 2⁶⁰.

Some n>10 terms may also be included harmlessly. For n>10 drop every deficiency penalty. A center summed over all departures and survival has mass one. Each fresh assignment has four possible incoming slots and three active outcomes of mass one half at each, hence mass six. Every path ends with at most n live labels and F is nondecreasing. Sum x^n 6^(j₁+j₂)/(k! j₁! j₂!) over the compositions of n. The multinomial identity gives (13x)^n/n!. Since the original owner count is at most 77 the remaining contribution is bounded by

    sum over n=11…77 of (13x)^n F_n / n! ≤ 1,749,669,341 / 2⁶⁰.

The two displayed ceilings together fit 34,359,738,368 / 2⁶⁰. This separation is made on the total number of initial and newly assigned direct owners, without limiting the number of layout or guard owners in the enlarged values.

## Small exact arithmetic

For each target word and mask S, count helper ranks strictly below the target on every coordinate in S. Use all 315 words with the original weights of total R=2025. Compute the affine center and fresh polynomials c+dY and a+bY for failure on at least S, using numerators over 16R. A center either leaves on a coordinate outside S or stays through all remaining requirements. A new helper can visit the requested sibling if the slot is outside S, send subject to its rank, or join the target and continue with this same word. No extra centered arrival is included.

An exact deficient set M satisfies r^|M| = sum over S⊆M of (r−1)^|S|. Hence in an integer accumulator use the target multiplicity times (−24)^|S| 25^(4−|S|) as the weight of (c+dY)^k (a+bY)^j. Divide by R·25⁴·(16R)^(k+j) and multiply by x^j/j! after forming the signed sum. There are 1,943 distinct affine tuples. The script verifies nonnegativity for every retained coefficient and the exact unrestricted center and fresh masses. It uses exact rational inequalities, with decimals only in the output.

Run `python3 -B Uniform2754ChainMixedFixTerminal.py` from trade2755.
