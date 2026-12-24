# D1 prefix, support and successor audit for CompactRows

**All 129 stressed rows fit on paper.** The rebuilt prefix and separate higher-length prices cost 481.021291 of 482.148838 μG, including the numerical uplift. The smallest row surplus is 1,681 ticks. The aggregate unused 1.127547 μG is internal leeway. Keep the existing ledger charge until certification.

The 129 rows are the cross-section in Uniform2754ChainRepairCompactRows.csv. Each row uses one width, one active load q and 26 first dates. A tick is 2⁻²⁰ μG. The calculation here exclusively addresses the gap term. The complete class, the independent 64-or-longer allowance and late dates retain their other owners.

## Linearizing the actual joint prefix

Freeze the branch, cut, geometric parameters, exact degrees and residual strategy chosen by the pricing script **before** evaluating any prefix. The choice may vary with width, q, date, length and priced degree where the menu permits it. Do not minimize over hidden incoming labels. For each homogeneous price at a specified tilt p and starting degree h the fee in a tier is the maximum of the corresponding scaled moments over d ≥ h. Thus a tier contributes its mass times that maximum. Summing masses and maximizing only afterward is invalid. MixCost.matrix, peak, peaks and maxima implement the first order, including the separately carried loss row. The exact part is a dot product and commutes with summation. Window and cut options shared across tiers stay outside this sum. The truncated maxima for the paired menu use its own degree hypothesis, not a full-range Weights.Sound assertion.

Each such fee, exact term and nonnegative sum is increasing for componentwise increases of the **sorted vector of rates**. In a tier the rates are h entries of 8, m entries of 4, then 2 through the recent count and 1 thereafter. The elementary symmetric coefficients multiplied by d! are exactly vector in MixCost, by adjoining the labels one at a time. The common scale is at least degreeScale as the numerical maximum includes max(11,t). The common 2 multiplies the fee once. At date one, pack_high_first.first computes the separate root from the histogram of the first digit, with c labels on that digit, probability of strict failure raised to c, and rates 2 on those c and 1 elsewhere. This uses the root menu without a forward pass.

For later dates sum all retained length fees, or work one at a time by GapPoolLinear. At a block boundary use the state (k,x,y,z,tx,ty,tz,e), where k,x,y are the age 0,1,2 counts, z bounds age 3, the bits bound the presence of badges at ages one through three, and e is the pending pair. A true bit represents 2 in projectedWindow. The extra paid flag can be ignored because neither the terminal tier nor any other transition depends on its value. Put n=q−k−x−y−z, s=0 if ty else y, B=y+z−s+n and

    E=(y+z−s+3(ty+tz))/2048+n startRate(u,b)
    D=E+s/2048.

The script's rate equals num/den of Alias29ContactsInitial at all 21 width/block combinations. In the exact two-variable polynomial of GapLoadProfile, move any spare age-four labels into the missing age-three positions. This is an upper bound since startRate ≤ 1/2048. Leave s age-two labels late-only. Bound both coordinates of each remaining eligible label by the larger one, using the indicated badges even when not physically present. The total of these B rates is at most E, by Alias29ContactsPairTariff.enter. Smoothing any two nonnegative rates of fixed sum increases their product, hence increases every elementary symmetric coefficient. Thus the load coefficients are majorized termwise by

    (1+(E/B)(X+Y))^B (1+Y/2048)^s

with first factor 1 for B=0. In particular the coefficient of X^a Y^(r−a) is the loop early[a] divided by the incoming mass. This supplies the joint inequality, including overlapping choices of halves, without independence of age counts.

Apply the block kernel with the **same** incoming e, halves and mask for both successor bits. The whole-row coefficient of i surviving labels goes to

    (i,k+r−i,x,min(y,q−k−x−r),[mask nonempty],tx,ty·[remainder positive],out).

Here mask is needMask and out is pending. A nonempty mask requires at least two arrivals in one half. Expansion of the product in the survivor variable gives step in pack_high_more0.cpp. Each selected pair removes two arrivals and contributes the falling-factorial choice for its half and one drop/keep factor. Average the common target word outside this product and divide by four once for a nonempty mask. Signed subset expansions are summed before taking the positive part. The full dependence on i, hit and out is retained. At a partial block read the same product at survivor variable one with the partial mask restrictions. Its tier has recent count min(q,k+r+x+y+[c<2]z), high count min(recent,[k+r>0]+tx+ty), and middle count min(recent−high,[c=0]tz). These dominate grouping for every FitsSummary in sorted-rate order, even if the middle count decreases when high increases. This explains why the age-three field must survive the cutoff.

## Omitted support

Fix the terminal fee with maximum M at (q,3,1). At any stage the scalar allowance per unit entering the stage is the remaining product of growth factors times M. One factor is bounded by

    swell(q)=(65/64)^q (67/64)^2 ≤ exp((2q+12)/128).

This follows from the 16^r kernel cap in GapClipIdle and GapClipShort and GapClipGrow.allPower. The same bound holds for the smoothed rows since E+D ≤ (2q+12)/2048. Let v be a retained incoming mass. If its first omitted total degree is R, the sum of omitted mass after the kernel is bounded by

    v λ^R/R! exp(λ),   λ=16(E+D).

Indeed the degree-r total is at most v λ^r/r! by coefficient comparison with the exponential, then (R+j)! ≥ R!j!. This covers both the capacity stop and an earlier epsilon break. The all-omitted initial states have their exact binomial tail. At each stage first grow the previous loss and add this new omitted mass. Charge that quantity to the current partial readout at the maximal tier. Only then add all small skipped full successors for the next stage. Charging those successors to the current readout would double count. No later payment depends on their identities.

For a backward certificate take Q to be the nonnegative continuation capped by the scalar allowance. For any discarded edge replacing the successor Q by that allowance is safe. For each retained state use the lesser of the resulting row price and the scalar allowance. The two alternatives are exactly the packed and scalar alternatives of paidRow, applied to actual Describes. The cutoff can vary by state, since paidRow is local. One can use RowPaid via WordCheck directly for this version. A single global Estimate cutoff alone does not encode the epsilon breaks. Unrolling the retained edges against the binomial initial masses gives precisely the above forward sums or less. The stage products can be rationalized by bounding exp(x) for 0≤x≤5/4 by its degree-20 Taylor sum plus x²¹/21! divided by 1−x/22.

## Successor sheets

I regenerated grid.tsv and input.tsv from Uniform2754ChainRepairInputs.py and ran Uniform2754ChainRepairCost.cpp with --archive. Both sheets.tsv and projected42.tsv matched the 16-bit schedule's inputs byte for byte. To reproduce with a fresh folder D from this directory run

    python3 -B Uniform2754ChainRepairInputs.py "$D"
    clang++ -std=c++17 -O3 -I/opt/homebrew/include -L/opt/homebrew/lib Uniform2754ChainRepairCost.cpp -lgmpxx -lgmp -o "$D/cost"
    "$D/cost" "$D" --archive
    cmp "$D/sheets.tsv" /tmp/primaryCapTrial16/sheets.tsv
    cmp "$D/projected42.tsv" /tmp/primaryCapTrial16/projected42.tsv

The integer comparison is to Coins.Integers.Good in RepairBillsInt. Use zero beyond each triangular domain. The following checks explain why the direction of each inequality is upper.

* The input census uses the actual mask moments, then superset inversion and radix 2^144. RepairDigits checks all entries nonnegative, that summing back over supersets gives the original moments, and that all decoded weights sum to den·6^d < 2^144. Every coefficient is consequently recovered without a carry. For the visit grid use a maximum over submasks and remove mask 15 **before** the transform if k>0. Only direct word grids use the direct price without this enlargement.
* In runrow, for k incoming and d new arrivals with h unassigned labels, multiply ceil(dot/denominator) by choose(d+h,d) and accumulate at (k,d+h). heavy uses the total grid bound 6^d times a ceiling on all masks and survivors. At 40 and 36 use exact counts below six, visit counts through 17 and heavy thereafter. The guard recurrence uses choose(j,h)·h!·rho[h] with the predecessor at j−h. At 40 divide the scaled guard by 1020^5 and store all five indices of previous holes. At 36 consume these **rounded** values, shifting the index by the mask size. This is upper40 followed by upper36.
* At 32 and 28 the tier is the first available population ≥ q. Use the tier's valid Wave cap and demand in quota. For j>0 the two choices of badge have the same due and share. Summing their cold terms gives 1+2^j and the two warm terms give 2^(10−min(9,44−t)+j)+2^(10−min(10,44−t)+j+1). The j=0 case is initialPay as g≤512−2^(9−cut). Keep the second choice only after decrementing g by the first due and only if still positive. This gives part, including its zero-quota identity. tensor convolves in chronological order with the updated count a+j and one unit per absent marker. reserve is the binomial expansion of the dropped labels, and bill multiplies by the falling factorial of the h free labels. Below nine use the individual survivor row with the exact/visit switch at five. From nine maximize each coefficient over all masks, and the successor over all counts ≤ a. From 16 maximize instead over counts 16 through the tier for the marker coefficients and 0 through the tier for the successor. The sums and denominators are those of BulkInt.large. All steps after mask inversion are nonnegative.
* The stored 42-bit mantissa is always rounded up including carry. Each subsequent stage reads the stored integer. Project by summing choose(i,k) times the entry (k,i−k) before dividing by i!·2^128. At 40 the separate residual uses only index zero, without i! when converted to binomial coefficients. Releases after 40 must use the path bound instead. The code inserts this restriction through RESIDUAL40. The suffix options use the projected tier before truncation to the actual degree support, keeping the actual q for the phase prefactor. The tier bound is legitimate on extra labels by nonnegativity and the falling-factorial identity (Q)_h (h)_r/(Q)_r=(Q−r)_(h−r)(h)_r for Q≥q. The r=1 zero needs the existing two-slot exclusion for the corresponding menu.

## Lengths 58 through 63

The price script originally zeroed six length columns and charged a single union at length 58. The theorem shortUpper sums the six occurrence costs separately. A single union estimate does not establish that inequality. There is a simpler direct replacement which preserves the sum. Use the existing four-layer proof in OrbitFirstMoment and OrbitFirstMarkov at length L with tilt T=59/50. By subFrame, a lengthEvent carries Many.roots for the whole L from some one of 2049 starts. The per-label average of the multiplicative charge is bounded by

    A(L)=1+sum over i=0..3 of (1+L·2^i)(T^(16/2^i)−1)/2048.

Indeed the bar now has L·2^i+1 positions, the same point bound applies, and each allotment still lies in an interval of length 16/2^i. Thus at physical date t=j+12 the entire contribution divided by the common weight is at most

    2049·A(L)^q / T^(16L−Wave.window(q,firstU(q),42−t,16L)).

This drops every prefix and path restriction. The bound follows by applying the exponential moment to the missing area and summing over the possible starts. For the six lengths, split the sum in shortUpper at 58 and use this argument directly, keeping the prefix menu only for 1 through 57. There is no need to encode this independent estimate as an ordinary menu. The already separate 64+ theorem is unchanged.

Uniform2754ChainDirectFixGapTail.py uses rational arithmetic from the actual firstU digits. Summing over 26 dates, 129 rows and six lengths gives 0.0259490823651 μG before rounding, or 27,328 ticks after rounding up once per row.

## Numerical checks and remaining boundary

    python3 -B alias29_high_source_inputs.py
    python3 -B Uniform2754ChainDirectFixGapCheck.py /tmp/primaryCapTrial16
    python3 -B Uniform2754ChainDirectFixGapTail.py
    python3 -B Uniform2754ChainDirectFixGap.py FRESH /tmp/high_extend/norm /tmp/primaryCapTrial16

The first command regenerated the 354,946 relevant full terms and 177,633 partial terms from the actual word profiles and matched both archives. The final three auxiliary full-block tables in tail.in are unused in this schedule. It also matched 6,586 initial moments and the 7,960 bytes of ordinary profiles to Alias29Alphabet.lean. The second command checked the histogram, all width/block rates, the phase scale, firstU against the Python sweep on dates 12–45, all 49,388 sheet indices and 1,312 projected successor entries. The last command needs a fresh output directory, the same input data as RepairLoss and the 16-bit run of RepairInteger. It rebuilds the whole prefix directly from tail.in and mom.in. In particular it does not trust the floating-point cache. It writes Uniform2754ChainDirectFixGapRows.csv. The two numeric columns are distinct charges, rounded upward separately and summed before comparison with capTicks.

This is a sensitivity check. The ordinary and partial expansions contain 359,534 and 177,633 input terms respectively. In both archives every used multiplier after the first signed coefficient is nonnegative. In the replay each signed coefficient x is raised by 10⁻⁸ |x| before summing, including cancellations. This exceeds the ordinary binary64 accumulation factor m·2⁻⁵³/(1−m·2⁻⁵³) even with m=400,000 for a normal sum. Additional factors 1.000001 on positive whole edges and loss growth and 1.00001 on exported masses stress the remaining forward arithmetic. Lengths 1 through 57 then receive a further 0.05% uplift and are rounded up individually. Do not add the old extra tick per length to these prices. The supplied cap is the comparison target, not a prescribed policy for spending the guard.

The unperturbed prefix, re-priced with these final rounding rules and direct tail, consumed 504,351,730 + 27,328 ticks. The minimum remaining across 129 rows was 1,681 ticks. These figures are a cross-check of the change in accounting.

A mathematical reduction and an arithmetic stress run do not certify the table generators. The following numerical interfaces remain for verification. Check that the archived signed arrays are the word and mask products, certify the finite forward recurrence with directed bounds, check the generated grids, local marker and geometric interval inequalities for the selected menus, and run the integer comparisons for the complete sheets. The compact endpoint products and their geometric inputs have their own verification track. No strict numerical allowance should be entered in the shared ledger solely on the basis of the stress run.
