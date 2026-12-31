# Checking the last retained census row

Conditional pass for LowBillAll2752 at 39ee4d59e, row 6.1.4.1.
The grouped input bound and the Walk upper evaluation are premises.
I checked the recurrence and the installed width conversions. I did
not rerun either full numerator computation or a Lean check.

In SourceWalkExact2752 at 275c88ebb the defining guard of mass
at b+1 is 1 ≤ b ≤ 6. Thus the invariant starts at mass 1 = 0,
not at an assumed population distribution. For any continuation
F the induction hypothesis applies to ordinaryStep F as well.
At each step group its expansion and the new ingress by the same
successor z. The coefficient of F at z is the sum of the old
masses times the ordinary transition into z, plus factor b times
the sum over the original prescription states of their weights
times the start transition into z. The induction only restricts
the second bit at evaluation of the old mass and successors.
Keep the actual false start bits on new ingress. The young
projection need not be injective, so group by addition before
decoding and retain the packed input for each original state.
The guard includes b = 6. At 7 the definition of total literally
adds factor 7 times numerator at zero to this mass evaluated on
terminal with false offset. The former uses the true offset.
Hence the two contributions give the stated integer Z without
intermediate rounding or rescaling a width price.

I compared all 69 entries by exact rational multiplication
with the script inputs at 9449e3f7c and RetainRefinedCaps2752 at
275c88ebb. For each load q from 6 through 28 and u = 16, 32, 64
take m,e from Uniform2754WorkerThreeWalkBill2752.UPPER and form

    widthTicks − (m · 2^e · 10^9) · weight(u,q) / (2^192 · deck(u,1,q)).

The smallest difference was at q = 22 and u = 32, between
0.001636 and 0.001637 tick. I also compared the 27 cut pairs
for q ≥ 20 with SixPrefix.settings at those widths. All matched.
The positive divisor makes each comparison equivalent to the
floor test. For the packed triple use the separate digit
inequalities on the actual integers. Monotonicity of extraction
would be invalid even for the units digit of 9 and 10 in base ten.

For each direct row multiply the grouped floor bound by its
nonnegative directDen and compose with the numerator transfer.
Then use the nine direct rewrites and the three width inequalities
at that same load. In SourceFinalCheck2752 the active guards begin
at q = 3 and q = 6 respectively, so this supplies both conjuncts
at each t in finRange 28, including both at q = 6. The paper
conclusion is conditional on the identified inputs. Two pilot
comparisons alone cannot prove it.
