# W1 receipts on the refined Walk

Use the definition of Receipt in [WalkPort §1](WalkPort2752.md), the grid on main at e47b349643 and the **refined** width columns U of [WalkBill §1](Uniform2754WorkerThreeWalkBill2752.md). The old numerical arguments to Receipt and the old terminalTicks must change. The structure itself can stay.

## The failing specialization

Take q=6, t=5. These are the ceilings of 10^9 times the individual pieces in **p order**. The final two columns are the minimum room required and the ceiling of the width sum. Each row has its own rounding.

| u | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | room | width |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|16|910|23144|63844|54569|35343|30659|10134|0|218603|218599|
|32|55|1383|3819|3283|2092|1856|1014|0|13502|13499|
|64|1|11|30|26|17|16|12|0|113|111|

For a finite check use [WalkExact.check](scripts/Uniform2754WorkerThreeWalkExact2752.py) at 6. Take ceil(UNIT·bill) on each entry of expected, before the sum. The independent check tags each start by a power of a radix strictly above the total numerator and recovers these same rational prices by divmod. The SHA-256 of the 24 rational lines in its serialization is f5961d43910272607056850ea73a52b04a0937518f9c2393e68bb838c9db0f1d. In particular the old example width6u16 asks for 180423 and even 218599 cannot be the room of an integral Receipt. The right comparison at each entry with ceiling k>0 is k−1 < 10^9·piece ≤ k. The lower inequalities matter for this counterexample.

## A uniform construction giving all 69 Receipts

Put K=10^9. Write X_p=piece S t i p. For the requested loads q=6…28 use S=settingsAt t through q=19. Above 19 use the explicit pairs in WalkBill §6 at this t. Other threshold values at this t do not enter a fixed width. Use the following lemma, generic in S,t,i and a natural U.

    (∀ p < 8, 0 ≤ X_p) →
    X_7 = 0 →
    widthCost S t i ≤ U/K →
    Receipt S t i (U+6).

Take ticks p = ⌈K X_p⌉₊ for p<7 and zero elsewhere. This is an actual function of the source rationals. No computation of a ceiling by the kernel is required. For paid split p<8 into p<7 or p=7. The first case follows by the natural ceiling upper inequality and positive division. The second follows by X_7=0. For room use Nat.ceil_lt_add_one on each nonnegative K X_p. Sum the seven strict comparisons, using nonemptiness of range 7. By sum_range_succ and X_7=0,

    ↑(∑ p<8, ticks p) < K · widthCost S t i + 7 ≤ ↑U + 7.

Cast the strict comparison back to naturals. This proves room at U+6. Receipt.sound gives the width inequality with this allowance. The nonnegativity premises follow from natural ticket numerators and denominators, Load.commonPrice and Load.unitCap. For p=7 unfold finalRoot and the first walk step. At origin the only nonzero digit has e=l=0. A nonempty demand needs at least two entrants. With empty demand the start forbids the zero output. The remaining output needs the next demand's bit zero, impossible because its start position is 4−a≥1 for the three first kinds a=1,2,3. This is the two-mask test of [WarmStages](WarmStages2752.md). Consequently the next continuation is zero on that output and each binomial term vanishes.

This reduces the numerical proof to **one upper integer per width**. There is no need to postulate 483 independent upper numerators. If using glue directly, pass the stronger width inequalities at U with no Receipt rounding. Keep the two totals distinct.

## Evaluator statement

Here is a natural-number specification for the remaining finite checks. Use [LightTotal](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) for the exact source, b=7−p, L_b=deckUnit gridUnit i q b, α_b=L₁/L_b. For b=1…6 the ratio L_b/L_(b+1) is den(u,b)^q times 8(16 radix b)^(q+1), so α_b is a positive integer including at b=7. Put P_j=prescribed grid u q e t₀ j for the two cuts e,t₀, and write W/V for 10^6 commonPrice·unitCap. Use billWeight_eq and pooledWeight_cross with positive denominators. In this section w=(k,x,y,z,tx,ty,tz) is a window. Use the finite domain of valid windows with total ≤q and zero tags on empty ages. Tags can be 0 through 3 on ordinary windows. At a marked start they are bits.

Define three finite arrays by these rules. Repeated keys add, absent keys have value zero.

1. Start(b,s,v) is the coefficient of successor v in the sum over n of slicedCost at start(young s), bits false,false, M=incomingWord u b q (start s). The symbol s here ranges over allMarked q, so the **original old age** is present in M. Ordinary(b,(i₀,w),v) is the same coefficient with w itself and bits i₀,true. In either case use as continuation the indicator of v=(h,w′), ignoring its second bit. For arbitrary continuations the second bit supplied at every edge is true.
2. End(h,w) is the sum over the four positions d of fast 5 gridUnit i q d h false w. Direct(s) is the sum with bits false,true at start s.
3. Start at M₁ identically zero. For b=1…6 compute

       M_(b+1)(v) = ∑ a M_b(a) Ordinary(b,a,v)
                     + α_b ∑ s P_(b−1)(s) Start(b,s,v).
       Z = ∑ a M₇(a) End(a) + α₇ ∑ s P₆(s) Direct(s).

The evaluator theorem to use is

    widthCost S t i = W Z / (V · 2^192 · L₁).

The checker need only produce a natural Zplus with Z≤Zplus and K W Zplus ≤ U V 2^192 L₁. All 69 printed UPPER pairs have nonnegative exponent, so take Zplus=m·2^e. This is a finite arithmetic claim, separate from the evaluator theorem. The checks below state how to verify the inequalities without assuming that a table of suggested answers is sound.

### Proof of the evaluator theorem

For b=1…6 specialize ready_grid S t at i and j=b−1 as a Fin 6. By definition of ready and HasLight this is Stored for warmSource at j. Unfold asMarked, jointSource and binding. Its value at each marked state is the weight of that state plus the debt at its lit count. This is P_j, including the debt at **every** marked state with that count. Hence use [finalStage_ungrouped_p](../../src/Uniform2754LightStageSplit.lean) with p=7−b. No extra seventh storage hypothesis is needed. For p=0 unfold the direct ticket and leave P₆ unpacked.

In walk, use vectorCostEq before taking coefficients. C=5, b≤7 and q≤28. For its digit bound let n=q−k−x, v=den(u,b)/2048 and N=num(u,b). The [RefinedGate](../../src/Uniform2754ChainRadiusProofPalette.lean) product has factors

    age 2 badge a      1+va(H+[a=4]E)
    age 3 badge a      1+v(aE+H)
    spare              1+N(E+H).

Read the badges in tag order as all ones, then the variants with prefixes [2], [4,2] and [4,1], truncated to the available count. In particular tag 3 undergoes eraseThree and then trim with the original tag. Every factor has degree ≤1 and value at (1,1) at most 1+8·4032 since N≤v≤4032. Thus the sum of all coefficients is below 2^(16q)≤2^448. The source radix is one greater than the sum, and exponents e+(q+1)l are distinct throughout the support. Extracting the coefficient by incomingWord is exact, and every digit is below 2^590. This verifies vectorCostEq on the unscaled argument. Never unpack a sum of scaled mass vectors in a slot justified for one argument.

Unfold slicedCost and slicedBill. The surviving n′ has k+x+n′≤q. For each e≤n′ take l=n′−e and c=k+n′. The scalar multiplier of a rank contribution is

    g(e,l) den(u,b)^(q−n′) (16 radix b)^(q−c),

where g is the preceding coefficient. For new follower count s′, outgoing bit h and tag t′ the next state is

    (h, s′, c−s′, x, rem, if s′=c then 0 else t′, tx, if rem=0 then 0 else ty)
    rem = min(y,q−c−x).

Here y is the age two count in the current window, unchanged by young. The four new counts sum to c+x+rem≤q. Thus every retained transition stays in the domain. This proves the coefficient description by finite distributivity, including coincident destinations. In particular all these operators are linear on nonnegative continuations. Summing over d commutes with the transitions. For each b, moving the transition from a continuation to a mass uses only sum_comm and mul_sum. Inductively M_(b+1) against any continuation equals the sum of starts at r=1…b against the suffix of ordinary steps r+1…b, each weighted by α_r. Apply this at six to End, add Direct and use α_b/L₁=1/L_b. The zero root proved above accounts for the omitted eighth ticket. This proves the equality.

## Checking an upper evaluation

The following one-sided version permits sharing the computations without requiring equality of large packed arrays. A table over a finite key type represents the sum of its entries per key. Give every absent key value zero. For each stage require upper bounds on the prescribed masses, the scalar transition coefficients at every live source and the two terminal functions. For an accumulator updated by a loop use this invariant at index j,

    exact initial + ∑ a<j exactContribution(a) ≤ currentUpper.

Its successor follows by add_le_add and the inequality of the rounded addition. For a product use nonnegativity and mul_le_mul. For scatter to multiple destinations prove this for an arbitrary destination with an indicator of key equality. At the end use the finite index partition. A sparse omission needs a zero contribution or a proof of domination by another allocated entry. Applying this lemma first to both sums in M_(b+1), then to the last two dots, gives Z≤Zplus by six inductions. The following gives the local checks for [the replay](scripts/Uniform2754WorkerThreeWalkBill2752.cpp).

### Prefix and transition keys

* Compute P_j from the binding's state and old functions. The stream implementation is [SixPrefix](scripts/Uniform2754WorkerThreeSixPrefix.py). At boot partition by its cutoff. On a step group by the surviving young fields, evaluate the old-age polynomial at one to bound every digit, and take each projection ceiling **after** summing its fiber. Apply the rank row, then the due ceiling at each output. Partition those rounded outputs into kept and spill by the tag and threshold tests. Add the old transfer separately to the spill. The identities to check at every j are kept=W_j and debt=D_j of the binding, then P_j(s)=W_j(s)+D_j(s.lit). They can also be checked by the Saved initial and advance equations in [WalkPort §3](WalkPort2752.md). The input of the numeric calculation needs the actual prescriptions even though ready_grid already supplies storage. In particular a bound just on their maximum is insufficient.
* For a signed-rank implementation take [slicedWord](../../src/Uniform2754ChainRadiusProofJointShiftHybridWord.lean) as the scalar reference. At fixed k,e,l,h,mode, compare the coefficient for every s′≤c and each of the four tags, summing tags only at s′=c. The inner read has width 512 if e+l≤5 and 768 otherwise. The outer width is 29 times that. One can avoid a radix-change lemma entirely by constructing the source row by these reads. For the [rank replay](scripts/Uniform2754WorkerThreeSixRank.py), enumerate four-bit demands m with low bit the incoming bit and zeros below 4−kind. Require e and l to cover twice the populations of the lower and upper two bits respectively. The falling-factorial product and 2^(4−popcount m) count the ordered assignments. For small rows the sum over projection supersets of (m>>1)+8h has alternating sign. Its coefficient for a fixed actual mask is the sum of (−1)^|B| over subsets B of the extra bits, which is one only for no extra bits. For wide rows use the free projection. For total A and thin B the empty demand gives tag coefficients (8B,4(A−B),0,0), the nonempty demand (0,0,A−B,2B). At a start remove the empty-demand h=0 term before resetting the destination tag. The signed calculation and nonnegative differences precede outward rounding.
* On an ordinary edge group by k,x,tx,rem,tr,e,l and mode. The remaining rank, multiplier and successor use only these fields. The discarded z,tz influence g and have already been included. At a start sum P times the old-age coefficient, keeping y,ty while taking that sum. For age-two and age-three tags in {0,1} these are exactly the powers in [WalkBill §2](Uniform2754WorkerThreeWalkBill2752.md). Thus the Horner sum over the old age is ordinary distribution of the scalar coefficients. Do not substitute these two tag cases for the four ordinary cases.

### Terminal keys and ceilings

Unfold fast over x′<(q+1)^2 and take (e,l)=(x′ mod (q+1), x′/(q+1)). The inverse is e+(q+1)l. For the surviving terms rowWeight gives g(e,l)·4096^(q−e−l)·23120^(q−c). At the terminal the admission scale is common to the three widths. Use [contracted](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean) with the corresponding offset, 0 or 1 for an ordinary bit and 2 for direct. In particular the direct term's second bit is true. For each d and selected mask m put prefix=m mod 2^d and due=2·prefix+[offset=1]. Group the weight by (r,d,m−prefix,s′) with r=popcount due. Exclude empty due for offset 2. The remaining bounds are s′≤c−r and 2r≤e+l<26+2r. The fee after taking the prefix uses only its remaining mask, d, r and s′ at fixed c and window. Thus addition of these weights before fee multiplication is valid.

For each such key the source [splitLanes](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean) is a finite dot. For every choice compute hot full minus quiet before taking a maximum, separately taking the quiet maximum. Take the cold maximum independently. The counter expansion is multiplication by 1+aX+bY for each factor (a,b). Induct on the factors by its three shifts. Total coefficient mass is at most 17^28, so these differences and maxima can use exact integers. Match p=t+u₀ and D=h+l₀ for hot indices t,h and cold indices u₀,l₀. Conversely the source p,t,D,h recovers the cold indices by subtraction. The admissible ranges enforce exactly these nonnegative indices and p≤25. Drop an assignment degree only after checking the front support lower bound (2 for q≤7, 1 through 19, 0 afterwards). The overlap formula D=n+e₀−i−b with b≤e₀−i gives D≥n. The cold third age is dropped only for d≥2.

Use the tariff of [WalkBill §4](Uniform2754WorkerThreeWalkBill2752.md) at the original tuple, with the grouped front choice when r>0 and basic when r=0. Retain the row maxima, front and rear high choice, isolated limit and last-rank ceilings of that section. Check its positive price numerators before any rounding. In the normalized evaluation let a=c−s′, on=s′+p, z₀=x−t−h and L=q−c−p−D. Then

    early = (a−i)+(on−j)+z₀,     length−early = L−z₀.

All four exponents are nonnegative by the row ranges. Expanding the shifts in the original dot therefore separates the fresh-count polynomial, rank column and last z₀ basis polynomial. Their indices obey L+D+a=q−on. At j≥6 only the price at zero survives and the remaining scale is independent of j. Pool those rows after their individual ceilings. Dividing out the powers of 2048 gives shifts 1+X/256 and 1+X/2048, factor 2048^(−i) at the fresh count and multiplier 10^6·2^320 D!/2048^D at the end. This proves the finite reassociation for the exact tariff. For upper inputs apply the accumulator invariant through these nonnegative products, then monotonicity of the ceiling. Multiply by the hot, cold and selected weights **after** this ceiling. Only then sum the matching rows. This gives the two required terminal upper comparisons.

### Arithmetic certificate and its scope

Represent each upper value by m·2^e, m a natural and e an integer. To check A/B≤m·2^e with B>0 compare A·2^max(0,−e) with Bm·2^max(0,e). For an addition align both operands to the larger exponent by ceiling division and apply the same check after normalization. For a product add exponents and use the exact mantissa product before normalization. For a ceiling at negative e divide m upward by 2^(−e). All follow from x≤d⌈x/d⌉ for positive d. A zero value is handled separately. This proves the accumulator conditions for the nonnegative sweep with the source checks above. Checking the last 69 divisions alone would leave Z≤Zplus unproved. Replaying the evaluator is a finite arithmetic check on paper. The script outputs are not kernel proofs of the source identities or evaluator traces.

## Close the grid

Use the three width arguments in glue. For q=6…19 use joined_eq_sum, with settingsAt t. For q=20…28 rewrite by joined_large and apply entire to flightUpper grid validated S t (check_grid S t) (ready_grid S t). Both grid facts are in [WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean). The two thresholds in all three width arguments must use the same S as the structural inequality.

For the literal Receipt route use U(q,u)+6 in every width, i.e. add 18 to each refinedTicks entry at q=6…28. No changes at loads one through five. Apply [terminalOfRows](RetainJointPort2752.md) with this replacement cap and sum, keeping paidThree, paidFourOnce and paidFive. The integer comparisons in billionths are

    widths               113464697411
    rounding room              69·6 = 414
    small loads             1382519568
    corrected terminal   114847217393
    allowed terminal     117578906000
    remaining              2731688607

Thus this route costs an additional 0.000000414 µG over the refined width-only argument, and 9.750810967 µG over the obsolete 105.096406426. With direct price 1016.442277 µG the sum is 1131.289494393 µG, and with grouped price 1016.573717 it is 1131.420934393 µG. These sums precede the single 0.123 µG fee. The width-only route keeps 114.847216979 µG. Each use of a direct price still requires its respective supplier.
