# Final closure audit at 2,752 bytes

Source checkout `1df039167`. Paper estimates only. Times below are
historical measurements or explicitly stated planning assumptions.
Source changes count UTF-8 text before helpers, imports and proof edits.
Keep all final numerical inequalities and the original domain of each check.

## Lossless high profiles

[ReaderCostAudit](ReaderCostAudit2752.md) §2 replaces the low and broad
tables by the two functions in Compact.Verified but leaves high alone.
The high output is checked for domination, so substituting an arbitrary
exact row would be unjustified. The following smaller witness preserves
every old high bit. It does not require generating a new envelope.

| Uniform2754PairedLowProfile | Rows | Pairs | Nonzero pairs | High bytes | Replacement | High saved | Low and wide saved |
|---|---:|---:|---:|---:|---:|---:|---:|
| 17B7 | 90 | 3930 | 2485 | 1194276 | 59523 | 1134753 | 6062901 |
| 17B9 | 90 | 3930 | 2485 | 1194626 | 59683 | 1134943 | 6064104 |
| 28B7 | 132 | 9504 | 6138 | 3684447 | 232548 | 3451899 | 15485940 |
| 28B9 | 132 | 9504 | 6138 | 3693420 | 232939 | 3460481 | 15505596 |

For k,d write s=365+20(k+d), n=6(k+d+1), X=2^s. Read the second
component P as n little-endian base-X fields. In all 444 explicit rows
the adjacent fields agree and their sum equals the first component A.
The duplication is suggested by the (1+X) in fullEntry multiplying
terms at even powers. We check it on the envelope itself. Retain the
17/28 dispatcher and zero defaults unchanged.

Let v_i be field 2i, g the gcd of all v_i or 1 for an all-zero row.
Write one mask bit per nonzero v_i. Pack just the positive v_i/g in
order at bit width w=max(1, bit length of the largest quotient).
The decoder scans i from zero through n/2−1. At a clear bit return zero
for that position without consuming a digit. Otherwise take the low w
bits, multiply by g, and shift the word right w. After i positions the
remaining word is the original shifted by w times the number of set
bits strictly below i, by induction. Each quotient fits one field.
Thus decoding produces v_i. Return

    (2 ∑ v_i, (1+X) ∑ v_i X^(2i)).

The second sum has no overlap after doubling the fields because v_i<X.
Both components are the old pair. This argument is for reproducing
the data. Soundness still comes from coversMatrix on every demanded
row and matrixProof, so the decoder needs no trusted input. Reuse one
decoded row for the cap and slab. Test downstream highPay as well as
the H and OK producers before claiming a timing gain.

Run `python3 -I -B docs/reduction/scripts/Shrink2752.py "$EXCLUDED"`
on the private source directory. The [counter](scripts/Shrink2752.py)
decodes the catHex trees, reconstructs each whole integer and checks
the cap. Stdout SHA-256
`0728cdbb6cfbede446ca837772a54e48f21f5893fd73cb4779b415d75e651bcb`.
The extra reduction is 9,182,076 bytes, bringing the combined profile
estimate to 52,300,617 bytes. A symbolic high envelope is another
option under [T1](../Uniform2754GatePlan.md), with a new comparison
needed if the envelope changes. Do not count the two alternatives twice.

## Largest twenty source tables

The ranked baseline has 9,671 modules and 542,586,301 bytes. These
twenty account for 88,807,243 bytes. The substitutions below remove
**82,202,192 bytes** of source before helper overhead. They leave
460,384,109 bytes in the closure. The additional saving beyond
[the first audit](ReaderCostAudit2752.md) and
[the second pass](ReaderCostRemainder2752.md) is 16,637,522 bytes
(high, M, F and C). Applying those earlier estimates too leaves
87,607,338 bytes, still 54,052,906 above 32 MiB. No changes have
been made to the security closure.

Each name has prefix Uniform2754. Units are decimal MB. Assign zero
minutes of savings to these substitutions until measured through their
consumers. Seventeen have no recorded timings. The three Store producers
took 1.06, 1.16 and 1.50 minutes respectively. Decoding may add time.

| Module | Fact and route | MB | MB saved |
|---|---|---:|---:|
| PairedLowProfile28B9 | P9 | 19.1998 | 18.9661 |
| PairedLowProfile28B7 | P7 | 19.1712 | 18.9378 |
| PairedLowProfile17B9 | P9 | 7.2593 | 7.1990 |
| PairedLowProfile17B7 | P7 | 7.2577 | 7.1977 |
| RimArithmeticFusionDepotEarly34 | D early | 3.8606 | 3.8594 |
| RimArithmeticEndExact78 | X | 2.6729 | 0.7558 |
| PairedLowMatrix | M | 2.6653 | 2.6643 |
| RimArithmeticFusionEarly34Data | F early | 2.4901 | 2.4126 |
| RimArithmeticDefShutTargetValues | V shutTargetBank | 2.4136 | 2.3954 |
| RimArithmeticDefShutSideValues | V shutSideBank | 2.4126 | 2.3955 |
| RimArithmeticDefDoubleValues | V doubleBank | 2.4108 | 2.3951 |
| RimArithmeticDefOneValues | V oneBank | 2.4102 | 2.3959 |
| RimArithmeticEndLagValues | V lagBank | 2.4096 | 2.3954 |
| RimArithmeticDefCenter | V centerBy abCompressed | 2.0348 | 2.0197 |
| RimArithmeticEndLastValues | V abCompressed with final true | 2.0343 | 2.0192 |
| RimArithmeticFusionDepotLate34 | D late | 1.8155 | 1.8147 |
| RimArithmeticFusionLate34Data | F late | 1.6677 | 1.5209 |
| ChainCompactStore3 | C depth 3 | 1.6242 | 0.1886 |
| ChainCompactStore4 | C depth 4 | 1.5864 | 0.1696 |
| ChainCompactStore9 | C depth 9 | 1.4107 | 0.4994 |

**P7 and P9.** At b=7 or 9, q=17 uses D=8 and q=28 uses D=9.
These are the low, high and broad witnesses for Verified, not proofs
in the producer. Use capital and slab at the indicated b and width 16
for low and broad. Keep the high comparison with the lossless representation
above. The 28 case must dispatch to the smaller table where prescribed.

**D.** The depot certifies available, equality of store to shelf on
every domain row through j=34. Put table first, then define store by
shelf n w table, giving reflexivity. Early uses Cap.lookup 3 n grid
and demand c<6. Late uses trim n on the whole triangle. Outside this
domain do not assume the old zero defaults. See [F1](CostTasks2752.md).

**F.** Each Data module supplies pages for the grouped pattern sum,
proves rows_eq for Pool.grouped L and sets up Q with weight parameter
179 early or 56 late. It also stores expected, which rows_eq does not
validate. Leave these declarations and the original pages dispatcher.
Only replace the five page lists. The counter compares each list with
the corresponding depot column literally. Early indices are 0,1,3,1,3.
Late indices are 0,1,2,1,2. Factor the common shelf into a predecessor
of both modules, avoiding a circular reference. In the page definition
map j=0..34 to the shared shelf at (0,index). The depot domain contains
each such key, so available proves entry equality, including the cases
where a reversed pair uses the same column. Equal lengths and the
unchanged getD fallback give equality everywhere. No general symmetry
of the shelf is assumed. Keep the expected comparison at the consumer.

**M.** PairedLowMatrix supplies slab9 for lit and lite at width 16.
All 96 explicit keys and pairs literally match the low part of
Profile17B9. On k<6 and d<8 use its low clause of Verified, which
identifies capital and slab with wide=false. Else the existing default
already computes those expressions. Define the function by that
default everywhere, independent of the later profile module.

**V.** These are paired even and odd evaluations at each c. Use the RHS
of the adjacent equality as the definition and prove that equality by
reflexivity, as in [the second pass](ReaderCostRemainder2752.md).
The first five use polar 4 on their respective banks with a 1544-bit
shift. Center uses centerBy. Last uses polar 3 on the extended pattern
with a 1300-bit shift. The numbers of paired checks in table order
are 78, 78, 77, 78, 78, 79, 79. The 547 substitutions remove the
literal witnesses only. Preserve the numeric comparisons that read them.

**X.** EndExact78 proves the crossTest upper bound against sparseReceipt
on c+h≤78, not equality to its external producer. No parametric equality
follows. The finite factor test in [F4](CostTasks2752.md)
finds zero remainder for all 3,160 entries on dividing by
(1020·32400²)^(78−c−h). Use quotient times factor where shorter,
leaving candidate78Checked and candidate78_le intact.

**C.** The Store modules supply the depth-indexed page tags and prototype
lookup for Page.price. There is no closed form justified for these
choices. Leave the 53-bit tags, starts and base intact. Instead of a
prototype dictionary, split each 1029-bit prototype into 49 little-endian
21-bit values. In these three modules, including chunk padding, each
row starts at zero or 2^20 and is nonincreasing. Record one bit for
the first value. Record successive drops in groups of four or six,
choosing the smaller encoding per module. Each group begins with its
maximum bit length in five bits. Store the drops at that width,
including width zero for all-zero groups.

Within each original 64-row chunk record 64 offsets of 16 bits each.
The counter checks the offsets fit and rebuilds all 8,512 prototypes,
including padding. At offset i, extract the initial value and subtract
the decoded differences in turn. Induct on position using the equality
of each original difference and its bounded-width field. Nonincrease
ensures exact subtraction. Return the sum of the recovered values
shifted by 21 times their positions. In protos keep the old decision
tree on i and replace its leaves with this one-row decoder at i%64.
Drop the outer fieldAt 1029 and its index, since the decoder already
returns that field. The savings count only the leaf changes. Do not
change the tag-to-slot lookup or the price checks. The measured byte
reduction of 857,641 is smaller than the gains from the other families.
Pilot this last because it introduces work per lookup.

## Twenty slowest recorded modules

Only 1,579 of 9,671 modules have best_s. These twenty sum to
12,817.77 seconds (213.63 module-minutes). Concurrent jobs and
different machine loads preclude reading this as elapsed build time.
The last column is a planning scenario, **not a measured speedup**.
It gives 78.42 module-minutes before extra producer work if the
fractions below hold, 39.21 at half those fractions. Actual savings
can be negative if a cache rebuilds at every consumer. Count zero
MB saved on these modules, whose bottleneck is computation. Preserve
the public conclusions and numeric endpoints. Load names take prefix
Uniform2754 and Cell names take Uniform2752FinalPProduct.

| Module | Fact and route | Peak MiB | Best min | Scenario min saved |
|---|---|---:|---:|---:|
| Load21A | L | 6417 | 13.03 | 5.86 |
| Load20A | L | 6213 | 12.16 | 5.47 |
| Load19A | L | 6537 | 11.82 | 5.32 |
| Cell12_16StepG | G | 7833 | 11.44 | 4.00 |
| Cell10_16StepG | G | 7723 | 11.22 | 3.93 |
| Load17A | L | 6605 | 11.21 | 5.04 |
| Load16A | L | 6601 | 11.02 | 4.96 |
| Cell10_32StepG | G | 7493 | 11.01 | 3.85 |
| Cell21_32StepG | G | 7672 | 10.85 | 3.80 |
| Load18A | L | 6374 | 10.85 | 4.88 |
| Cell12_32StepG | G | 7655 | 10.74 | 3.76 |
| Cell20_16StepG | G | 7705 | 10.54 | 3.69 |
| Cell11_16StepG | G | 7659 | 10.45 | 3.66 |
| Cell11_32StepG | G | 7664 | 10.20 | 3.57 |
| Cell6_16Data | R | 11168 | 9.86 | 1.97 |
| Cell19_16StepG | G | 7414 | 9.65 | 3.38 |
| Load20Stage1 | S | 11215 | 9.42 | 1.41 |
| Cell19_32StepG | G | 7666 | 9.42 | 3.30 |
| Cell13_16StepG | G | 7666 | 9.41 | 3.29 |
| Cell21_16StepG | G | 7662 | 9.35 | 3.27 |

**L, 45%.** For each q, LoadqA constructs earlyTables 16 q, checks
Tree.test b0 z0, obtains V0 by cached and A1 by phaseNext, and
identifies b1 with uniform at stage one. These are not ten verified
stages. The expensive candidate generator does construct ten stages.
Use [the first audit](ReaderCostAudit2752.md) §3. Cache only poly by
(n,y,z,ty,tz,num,den), retaining the original busy term and addresses.
For a+c≤6 write the series as Y(L) Z(E+L). The coefficient is
∑_{i≤c} Y_i Z_{a+c−i} choose(a+c−i,a) by binomial expansion.
Terms of total degree above six cannot contribute. Both exponents
are below stride 29 and the sum of coefficients is below 2^256.
This replaces each bivariate calculation with two seven-term arrays.
Leave broad, rare and Tree.test untruncated. A 50% time share for
poly and a 90% reduction in that share approximate reuse of 16,764
distinct requests among 244,200, allowing some lookup overhead.

**G, 35%.** At each listed (q,u) keep radBankq_u_eq for its own
radial bank, wf_ok_all for dates 0 through 11, and guard_ok for date
11 over ranks 0 through 2001. The guard fee bank is already shared by q.
The projected savings concern the checks themselves. Field k=4..51
in a padding test equals pairLane at k−3 by definition, so prove the
middle 48 fields once. Retain the 24 endpoint comparisons, scalar
bound and lane monotonicity. At date 11 the arrival and denominator
depend on k,x+y,h,w at fixed q. Use representatives (k,x+y,0,h,w)
for 714 classes of the 2,001 supported states. Check equality of the
actual packed bank pair to the representative before transporting the
guard. Without that equality keep the original test. Do not identify
width-dependent radial banks. See [the first audit](ReaderCostAudit2752.md)
§4. Assuming padding and guard each use 30% of time and each falls
by about 60% gives 36%, rounded down to 35% for extra indexing. A
stronger alternative is [fusion with rounding](ReaderTime2752.md).
Do not add its savings to this scenario.

**R, 20%.** Cell6_16Data proves the guard and edge bank equations,
rank inverse, twelve well-formedness checks, eleven step checks,
the guard and receipt6_16, giving cellTable6_16 from a PPage.
This older cell uses 462 ranks. Its own pairLane has the same
k−3 identity. For a step retain all term and scalar bounds.
With B=2^144 and each of the 48 compared fields below B/2, put
a B/2 sentinel in each minuend field. Subtract the packed subtrahend.
No borrow crosses a field and each surviving sentinel bit is equivalent
to the original weak inequality. Check bounds on both sides after
scaling, falling back on scalar checks whenever a top bit is used.
Padding and step comparisons taking one third of time with 60% of
that work removed give 20%. Do not substitute a cap-nine guard here.

**S, 15%.** Load20Stage1 establishes q1, Tree.test a1 t1, from 64
leaf checks and 63 joins. At depth one use the existing phase equality
and [lastThree route](ReaderTime2752.md) to compare legacy hits at
the actual key. A tree read on a matching stored key returns its leaf,
whose correctness comes from the old test. Use the current test at
every miss and reassemble by Tree.join. No identical shapes or new
assumption about depth four is needed. This is separate from L's
candidate generation. The scenario assumes 30% hits with half of
their former cost saved. Check hit rate on the chosen split first.

## Reproduction and pilots

Run the same counter with the ranked TSV as a second argument.
It verifies the baseline totals, table lengths, exact matches for
M and F, factor divisibility and prototype decoding. Full stdout
SHA-256 `ed6523d59abe2efcd97f69774c452cd44a71f70e43f773c9ab63329c35a21f69`.
No private inventory or generated witnesses are included.

For size, try Profile28B9 plus its H checks and a complete Run consumer,
then F with D on one early triangle and one late triangle. For time,
try Load21A and a full consumer, and Cell12_16StepG together with
the receipt. Record the sum of producer and consumer seconds and peak
resident memory separately. Neither timing only the new producer nor
timing a reflexive equality measures the full cost.

## A shared decoder for the high rows

Compute both outputs by recursion on the number of pairs r, before
multiplying by the row gcd. Return (0,0) at zero. Otherwise set
a to the low w-bit field if mask bit zero is set and to zero if
clear. Let (b,p) be the recursive result with r−1 pairs and the
mask shifted down one, shifting the word down w only in the set case.
Return (a+b, a+2^(2s) p). Induction gives the sum of the decoded
quotients and their polynomial at 2^(2s). Indeed a contributes the
constant term and the tail multiplication raises each index by one.
Multiply the first coordinate by 2g and the second by g(1+2^s)
only after the scan. These identities hold for arbitrary inputs and
the preceding finite reconstruction gives the original pair on the
installed rows. Computing g once per row also avoids a multiply at
each recursive call.

[ShrinkProfile2752](../../src/ShrinkProfile2752.lean) implements the quotient scan. The [isolated test generator](scripts/ShrinkProfile2752.py) takes the excluded directory and prints the single-file check of the 17B9 high entry (0,8,true), SHA-256 cf8fcbdd588502126527d676787fa57d5fd32ffc15eae07e7515ca0aa221c329. This 7857-byte file passed in 0.701 seconds including startup with 425181184 bytes sampled peak. The scan and reconstruction theorems use propext only. The installed equality used no axioms. This does not time downstream use or change any profile table.

## Full-width simultaneous comparison without a spare bit

For G and R the optional sentinel test in ReaderCostAudit needs a
fallback on high fields. The following alternative uses one subtraction
and a carry mask and accepts arbitrary full-width lanes.

Write B=2^b. To test Y_i≤X_i for i<n, take X and Y truncated to n
little-endian base-B fields and first require Y≤X. Put D=X−Y. Form
M by OR of 1 shifted left by bj for j=0 through n. Check

    ((D XOR Y XOR X) AND M) = 0.

In D+Y=X the carry into bit k is the XOR of the three bits at k.
Indeed after division by 2^k the quotient of the sum is the sum of
the quotients plus either zero or one by Euclidean division. Its
parity distinguishes these two possibilities. The mask forces the
zero choice at every boundary bj. Subtract B times the quotient
identity at j+1 from the one at j. This yields X_i=D_i+Y_i at i=j,
hence the desired inequality. Conversely if every digit comparison
passes, subtract termwise in the base-B expansions. All differences
are legal digits and the resulting addition has no boundary carries.
For a sound checker only the forward implication is required.

Use X from fields 3..50 of tp.2 and Y from 4..51. The low padding
check identifies field 3 with tp.1, so the conclusions are exactly
the 48 monotonicity inequalities. No high-bit side condition, and
no assumption about overflow above field 71. Test the two padding
ends separately. For a step comparison the same method requires
proof that scaling produced the intended individual digits before
testing the packed comparison. No such scaling occurs in monotonicity.

[ShrinkCarry2752](../../src/ShrinkCarry2752.lean) proves the forward implication, permitting extra upper digits when Y≤X. For monotone48 we can skip truncation since division by the extra field makes Y≤X automatic. The guarded standalone run took 2.903 s including startup and peaked at 447561728 bytes sampled. This measures proof checking, not StepG.

### Checking the stored pair

Use the old supportedB branch. On an active pair (T,P) retain T<B.
For B=2^144 let rep(m)=(B^m−1)/(B−1). Check P % B^4 = T rep(4)
and (P / B^52) % B^20 = field(51) rep(20), where field(i) is digit
i of P. For any z<B the jth digit of z rep(m) is z for j<m,
by expanding the geometric sum (or the existing rep144_eq_encode).
Reduction modulo B^m preserves digits j<m, and dividing by B^52
advances the digit index by 52. Hence the two tests imply the old
low and high padding relations. For 4≤k<52 use field(k) itself.
Apply monotone48, substituting T for field(3) on the first comparison.
These give every conjunct of checkWellFormedAt at the same rank.

The isolated arithmetic experiment used 128 descending panels with
digits B−1−i−j·2^138 at fields 3+j for 0≤i<128 and 0≤j≤48.
They cross the high bit. Write R=rep(49). The weighted index sum
∑ j B^j equals (49 B^49−B R)/(B−1) by multiplying through by B−1.
This constructs each panel without a 49-element loop. Lean reported
18.5 ms for the packed comparison check and 543 ms for 48 individual
shift, remainder and comparison tests per panel. A final-field
increase by 2^139 at i=7 failed both tests. The run including startup
took 2.976 seconds and sampled 542490624 bytes peak. The packed check
and rejection depended on propext only, the scalar check on no axioms.
This is an arithmetic microbenchmark without state lookup, padding,
bank construction or guard checks. Do not extrapolate its ratio to G.

[Benchmark generator](scripts/ShrinkCarryBench2752.py) stdout SHA-256 baadfa5e8bf47756e70c9b64822ba1a512231c6969ae4912b3584fdb0f8e49d0.

[ShrinkWellFormed2752](../../src/ShrinkWellFormed2752.lean) links the two padding checks and the full-width comparison to the original checkWellFormedAt at an arbitrary rank. No generated consumer has been changed.

### One installed StepG slice

For (q,u)=(12,16) use the original bank11_12_16 and stateBankCell
on the first old interval [0,100). In general a quick checkRange on
[a,b) gives the ordinary checkRange on the same interval. Unfold
List.all and at each d in range(b−a) apply quickWellFormedAt_sound
at rank a+d. This also handles a≥b, where the range is empty.
For the pilot time both Boolean checks independently in the same
module. Use only the quick result to produce the ordinary conclusion
by the interval lemma. The original Boolean check is a timing control
and should be omitted in a production substitution. All joins can then
keep their original statements. This slice by itself says nothing about
the other ranks or the guard.

[ShrinkSlice2752](../../src/ShrinkSlice2752.lean) checks the original interval through the packed test and includes the old test solely as a profiling control. Queue results pending.

### Apply the carry test to all 49 guard lanes

At fixed q and rank use the same supportedB test as checkGuardAt.
For a supported state s let d be the list of arrivals used in
guardNumWith, and g(t,r) the bank entry at guardIdx(s.k,t,r).
The numerator is the dot of d with the list of five entries for r.
Let P(f)=∑_{r<49} f(r) X^r. Form the polynomials

    Y = dot(d, [P(g(t,·)) for t in range(5)])
    Xpay = guardDen(q,s) P(r↦pairLane(tp,r)).

Use list zipWith and sum for the dot, ending at the shorter list.
Coefficient extraction at r<49 gives guardNumWith and the scaled
price respectively. This follows by induction on both lists, using
additivity and the coefficient rule for a constant multiple. The
same induction shows that evaluation commutes with the dot. No length
hypothesis on d is necessary. A bank row polynomial evaluation at
fixed radix depends only on the bank, k and t, not on s.x or s.y.

Set B=2^1024. Check Y(1)<B and Xpay(1)<B and then
fits(1024,49,Xpay(B),Y(B)). The two checks at one bound every
coefficient since all are nonnegative. By packed_digit each field
is exactly the corresponding coefficient. Apply fits_le at each r
to recover every scalar inequality. Fall back to the old test if a
mass check fails. Unlike comparing the packed naturals directly,
this rules out cross-field borrowing, and the mass checks rule out
cross-field carries during formation. The safety proof does not
depend on proving 1024 bits adequate in advance. This is an
alternative to transporting guard checks between ranks and can be
combined with that transport on the representatives only.

### Replay at bbb9c7dc8

Run the same script from the checkout root, with the generated source
directory and the original 30 December 13:00 UTC inventory, appending
`bbb9c7dc8b3e96918b6b80a92b235cb0d129bff8` as the third argument.
The optional argument checks every inventory entry by byte size against
the indicated git tree (8,629 modules) or generated directory (1,042).
All 9,671 match. The ranking output still hashes to
`ed6523d59abe2efcd97f69774c452cd44a71f70e43f773c9ab63329c35a21f69`.
This checks the fixed inventory only. It does not establish unchanged
contents at equal length, discover new dependencies or refresh timings.

[ShrinkGuardDot2752](../../src/ShrinkGuardDot2752.lean) proves the 49 simultaneous dot bounds from the protected comparison and both mass checks.

[ShrinkGuardAt2752](../../src/ShrinkGuardAt2752.lean) specializes the dot bound to guardNumWith and proves equality with checkGuardAt using the original test on failure.

### First guard slice

A standalone Lean 4.33.1 model with 64 synthetic ranks measured
556 ms packed against 1.99 s scalar (sampled process peak 885,391,360
bytes). It used a List.range sum for polynomial evaluation and five
shared functions f(t,r) = (50-r) 2^310 + t. At rank i use weights
2^185+i+t, price (50-r) 2^130+i, denominator 2^369. These are
arithmetic costs only, without installed lookups or the Finset
implementation. Both tests returned true.

For the real pilot use the first StepG guard interval [0,32) from
Cell12_16 with its installed gBankQ12. Check packedGuardAt alone by
kernel reduction. Then every original checkGuardAt follows pointwise
by packed_sound, using List.all_eq_true on the same range. Compare
against the scalar reduction on that interval. A packed failure could
mean an insufficient radix. The existing guard theorem would still
hold and quickGuardAt would still be equivalent by its fallback.

[ShrinkGuardSlice2752](../../src/ShrinkGuardSlice2752.lean) compares the first installed guard interval and transports a successful packed test to the scalar goal. The two reductions are diagnostics pending validation.

### A guard key with no representative lookup

Define the six arguments of an installed guard comparison as
(k, x+y, h, w, top, panel), keeping q and the guard bank fixed.
For any state s and any actual pair tp use state
s' = (s.k,s.x+s.y,0,s.h,s.w) and the **same** tp. Then

    weights q s' = weights q s
    guardDen q s' = guardDen q s.

Both follow by the natural identity (a−x)−y = a−(x+y), including
underflow. Since k is unchanged, the five bank rows agree. Thus the
entire Boolean test is unchanged. Apply canonNat to all six arguments
before this test, with canonNat_eq at each position. Retain the
original support test on s. This proves equality to packedGuardAt
for every rank, without assuming that any second bank pair is equal
to the first. For distinct pairs the keys remain distinct.

For buildGuardBank itself, two supported in-range input indices with
the same first four arguments also have equal pre-build leaf values.
Indeed guardNumWith agrees by bankDot, hence the same ceiling at
every lane, so congruence of foldl and padPanel gives equality of the
leaf. This explains the possible reuse without assuming it for
arbitrary evaluated banks. For cap 9 and q at least 9 there are
choose(13,4)−1 = 714 first-four keys (nonnegative quadruples with
sum at most 9, except k=9). Kernel caching is local to the reduction,
so measure larger intervals as well as single small slices.

[ShrinkGuardKey2752](../../src/ShrinkGuardKey2752.lean) preserves the unrounded guard numerator and denominator, the rounded leaf and the packed test under canonicalization.

### Regroup guard slices by the unused coordinate

The installed 32-rank slices largely defeat reuse. Append the unused
coordinate v = n−k−x−y−h−w to the state, so its six coordinates sum
to n. Enumerate in order (k,h,w,v,x,y), dropping the final coordinate
when looking up the scheduling state. Restore y by subtraction and
address the original rank of (k,x,y,h,w). Now x+y is constant as
the innermost coordinate x varies. Neither bank is reordered.

Write T(k,h,w,v,x) = (k,x,n−k−h−w−v−x,h,w) and
U(k,x,y,h,w) = (k,h,w,n−k−x−y−h−w,x). For count at most n,
U has count at most n and T(U(s))=s by natural subtraction.
For any original rank i below numStates n, check once that the
scheduling bank returns s of count at most n with rank s=i.
This reverse check is separate from checkRankInv. By rank_state_inv,
rank (U s) is in range and decodes as U s. Hence the new check at
rank (U s) verifies the original predicate at i. Joining slices uses
checkRange_join unchanged. This covers unsupported and padding ranks
inside the original interval, without restricting the predicate.

[ShrinkGuardOrder2752.py](scripts/ShrinkGuardOrder2752.py) checks
the permutation at n=9. Its stdout SHA256 is
`c1b5acf030c5aa9474c5e3b965f434f6ef1e7b982dfa065f75ba238e873a8de3`.
At width 32 the sum of distinct supported (k,x+y,h,w) counts across
slices drops from 1856 to 753. At width 128 it falls from 1465 to
721. These are potential evaluations, excluding lookup overhead.

[ShrinkGuardOrder2752](../../src/ShrinkGuardOrder2752.lean) proves scheduled coverage for any predicate from the two bank inverses, then specializes it to all original guards.

[ShrinkGuardNine2752](../../src/ShrinkGuardNine2752.lean) checks the reverse direction once at cap 9 and gives a 2,002-rank guard implication independent of q and the tested banks.

## Profile adapter and replacement files

The inventory replay at main `44fd8f01a` has the same output digest
as above with the same frozen inventory. For any b,Q,D and H : Table
let exactRows b flag be the pair of capital and slab at registered,
16,b,k,d,flag,i. Define exactData b H by these two exactRows with
flags false and true, and high H. Then

    Verified b Q D (exactData b H) ↔
      ∀ k : Fin 6, ∀ d : Fin (Q+1), ∀ i : Bool, 8 ≤ d.val →
        k.val + d.val ≤ Q →
        coversMatrix 16 b k.val d.val i
          (H k.val d.val i).1 (H k.val d.val i).2 = true.

Project the middle conjunct forward. Insert the middle proof between
two pointwise reflexivities backward. In particular Verified for T
implies Verified for exactData b T.high, so stageLe still applies under
its original assumptions. No extensional agreement off domain is used.

For Q=28 use H k d i = if k+d≤17 then H₀ k d i else H₁ k d i.
Under the first guard d≤17, so use the Q=17 middle projection
at the same d with its smaller bound. Otherwise the suffix proof
requires 17<k+d≤28 and k<6, implying d≥13. This suffices for the
same exactData construction at any D. The original low and broad
dispatch can equally be retained since each branch now returns the
same function. For drop-in files preserve that dispatch and the
original names. Leave coverage at 17 and the three H checks at 28
in the checking path. Never infer coverage from the row encoding.

[ShrinkExactRows2752](../../src/ShrinkExactRows2752.lean) reduces Verified to the coverage test, recovers the stage bound and glues the 17 and 28 profiles.

Run `python3 -I -B docs/reduction/scripts/Shrink2752.py --emit "$EXCLUDED" "$NEW"`
with a fresh destination outside the checkout. Use ShrinkProfile2752
alongside the four output modules. Original bytes 52,887,928, emitted
587,503 plus 1,355 for the decoder, net saving 52,299,070 before any
manifest edits. A second read using popcounts below each index to seek
directly in z recovered all 444 pairs and the four zero defaults.
These are file measurements, with checking cost still open. Stdout
SHA-256 is `25c05b19c3c40db08cd76e29bfe260ff4656c6416511a016b04d3a858dcb569b`.

    562ddb6848d2c1718420d13ae3c95d3b69629cc6064c84011d6063c9b7da27a6 Uniform2754PairedLowProfile17B7.lean 60097
    824430d1a26deb2cb3078a265e44c97fbd262c4835914951b3aaf04e56f29aa9 Uniform2754PairedLowProfile17B9.lean 60257
    369644cf74c94b158075d3341e7f459bf28097b9392b68119db7c4d2a12d2413 Uniform2754PairedLowProfile28B7.lean 233379
    5fd8a4b2c5aab58701157c75a123d343f5dd65e8473e28a4929d04898b695d90 Uniform2754PairedLowProfile28B9.lean 233770

### Depot implementation and the early grid

Early Grid34 uses Early34Data in grid_shelf. Referencing Grid34 from
Data would create a cycle. Move only the private grid literals and
the definition of grid into Early34Data before page0, with the same
namespace. Keep grid_shelf in Grid34 and retain its full comparison,
including the reversed keys. Use the interval bridge in both Data
producers. The late shelf takes trim directly.

For arbitrary T, n, w and column v, define page as map of
shelf n w T v over range (n+1). For P : Shelf and e giving equality
of that column on j≤n, List.map_congr_left and mem_range give the
same list for P. Mapping the same optional lookup and default over
this equality gives the same read for arbitrary j. This includes
out-of-range reads. For an old depot use e = available at a domain
member. For the replacement depot take P = shelf n w T everywhere
and e by reflexivity. This only replaces the stored columns. Keep
the later fits, sums, grid_shelf and expected checks.

[ShrinkDepot2752](../../src/ShrinkDepot2752.lean) proves list and defaulted read equality on the finite shelf domain. Both standalone proofs use propext and Quot.sound.

Run the same generator with `--tables` in place of `--emit` and
a second fresh destination to reproduce D, F, X, M and V. Use all
five grid and fusion files together with ShrinkDepot2752. The fourteen
source files total 3,467,162 bytes replacing 32,502,718, a net saving
of 29,034,905 including the 651-byte helper. The generator checks
the 96 keys of M and the ten source pages, performs all 3,160 exact
divisions in X, and replaces 547 paired definitions in V. The eventual
numerical checks remain necessary. Stdout SHA-256
`0099e71048841f0e0242d30391483d3fb2f2135d3ec772bd594881fb0920dd6d`.

    b1c0a02c5866ed487b50df9fc779c71809a40f4a5b3627cb3962f649de806b38 Uniform2754RimArithmeticEndIntervalGrid34.lean 857
    d32c170cd54117d2e53204e654d7e91adc457d84fbc2c1d89e540b2a146237d0 Uniform2754RimArithmeticFusionDepotEarly34.lean 856
    5cb85fcb9dadf828bbd4de0330d7568b2d9734ea5dad6d45a953974f304d8d67 Uniform2754RimArithmeticFusionEarly34Data.lean 1281627
    d9a87b594715c06838076120d97a11a01327366ca97321df70a489c802a1212a Uniform2754RimArithmeticFusionDepotLate34.lean 764
    d40e62e5df7c77590194957b6fb8629cea5b7d8ca789be2156290f8983fc20a6 Uniform2754RimArithmeticFusionLate34Data.lean 147029
    99315329f44cae838e288a1cfb2be6a88689a7c560804029a07dd42b80c7bd08 Uniform2754RimArithmeticEndExact78.lean 1917100
    49ac0dce5fbdeae8d8769e3b898cc1503d15440e196a2f7829ed19644ef25b4e Uniform2754PairedLowMatrix.lean 1007
    5063440d538d9de66e9b42d57d3b37454d082130fc5ea022fddcf73bd1c38270 Uniform2754RimArithmeticDefShutTargetValues.lean 19716
    acd830492945ae884348e07d61c2e97fd1218a536f844e923efdde274b1bb5ac Uniform2754RimArithmeticDefShutSideValues.lean 18446
    74e1831526602a2e2b07b74916f3c512999e0d7d4c30c68e0557f799d096705b Uniform2754RimArithmeticDefDoubleValues.lean 16964
    2f0a6a24e931ad05de4252248378d60979ee0549714c594f21c321c11ce2d9f1 Uniform2754RimArithmeticDefOneValues.lean 15271
    f1268611432635dbe3739b5841ba8564939f24f930b5863cadd6ef91ced66c03 Uniform2754RimArithmeticEndLagValues.lean 15269
    9b80ebde34c8a002efc6450ad15657c8040b78739b792ca79880744e58fd8545 Uniform2754RimArithmeticDefCenter.lean 16138
    ac5d295e76e67d247015bc446ff84a7d4c194685bc45293ec122a52adc51d1a2 Uniform2754RimArithmeticEndLastValues.lean 16118

### Separate build probes

Use fresh module names ending in Closed2752 with the same declaration
names. In a probe replace the old import by the closed import throughout
the path, never import the two competing definitions together.
For a profile at 17 prove the high comparison by reduction and apply
exactData_iff. For a profile at 28 keep the three original high slices,
combining by cases on k=0,…,5 to prove the suffix premise. Use
exactData_extend, with the Q=17 checked theorem for the prefix.
The dispatch on low and broad still requires a case split to unfold
the if, or can be dropped in the probe since both branches are now
definitionally the same. At 8 and 10 retain the old conversion from
9. The bridge statement for each profile is Verified at the original
parameters, which suffices for stageLe on the original domain.

The two [B9](../../src/Uniform2754PairedLowProfile28B9OKClosed2752.lean)
and [B7](../../src/Uniform2754PairedLowProfile28B7OKClosed2752.lean)
probes use ClosedProfile namespaces to coexist with the original
profiles. They test all four Verified statements and the conversions
to the remaining b values with the original high comparisons.

The [early](../../src/Uniform2754RimArithmeticFusionDepotEarly34Closed2752.lean)
and [late](../../src/Uniform2754RimArithmeticFusionDepotLate34Closed2752.lean)
probes use ClosedEarly34 and ClosedLate34. Their available theorems
target the original domains with the original lookup and trim tables.
The early path retains grid_shelf as a separate test.

[ClosedTables.candidate78_le](../../src/Uniform2754RimArithmeticEndExact78Closed2752.lean)
uses the factored ledger in the original crossTest. The
[ClosedMatrix.slab9_eq](../../src/Uniform2754PairedLowMatrixClosed2752.lean)
bridge is unconditional, including the former explicit rectangle.

### Direct pair selectors and prototype bridges

In the seven V probes replace the entire selector by
`if c ≤ bound then pair c else (0,0)`. For c≤bound the positive
branch is exactly the old pairs_eq target. For larger c the negative
branch gives the same zero pair as the final wildcard. The named
intermediate literals have no external uses in the surveyed Rim
modules. In Center recover the odd/even read by rewriting with the
selector theorem and splitting on odd. This drops the case trees
as well as the literals. The generator above retains intermediate
names as a fallback.

For C the decoder state is (previous value, width, remaining word).
Store the initial bit separately. At step j from 0 through 47 read
a width exactly when j modulo the group size is zero. Otherwise
reuse the width. Read the next drop and shift past it. Its difference
from the previous value, subtracted as previous minus drop, equals
the next value by monotonicity. This is the induction step for the
state invariant after j drops. On zero remaining steps the last
value is the remaining packed row. Otherwise emit the previous value
plus the recursive tail shifted by 21. The result is the original
row by induction on the remaining count. Check every encoded row
against the source integer in the generator.

For a Lean bridge compare the two protos on indices below the final
chunk boundary N. For i≥N both trees take only right branches, since
all thresholds are below N. Each final leaf depends only on i%64.
Thus reducing i to N-64+i%64 gives the same result for both trees
when N is a positive multiple of 64. The generator can avoid a
large symbolic tree proof by comparing the two leaves for each of
the 64 residues per chunk, and composing those proofs at each if
using congruence. Applying the resulting equality at base k + slot
gives lookup equality without a slot bound. Read uses unchanged tags.

Seven ClosedTables selector modules total 6,548 bytes. Each proves
the original bounded pairs_eq and a pairs_zero above the bound.
[Center](../../src/Uniform2754RimArithmeticDefCenterClosed2752.lean)
also checks the two projections. This variant replaces the seven V
files emitted by --tables when individual pair names are unused.

[ShrinkProto2752](../../src/ShrinkProto2752.lean) implements the delta decoder and the branch congruence fork. The standalone fork theorem uses no axioms. A 64-read constant-row kernel test took 163 ms.

[ShrinkProtoLeaf2752](../../src/ShrinkProtoLeaf2752.lean) lifts the 64 residue comparisons to an arbitrary index. A standalone three-leaf comparison using the fieldAt formula checked without axioms.

Run the generator with `--stores` and a fresh destination. The three
Closed modules total 3,763,868 bytes versus 4,621,371 originally.
With ShrinkProto2752 the saving is 856,716 bytes. The Bridge modules
import both versions for audit only. Production would use just the
closed versions and still run price checks. The generator checks
8,512 row decodes. Stdout SHA-256
`b14a47f2ea93e55e45d44c479d10e814ead3fc65131a595dac30690d0bd33939`.

    64a4ec4d97466cfec048461d60d7e1ae649a472113e4c06aeb7de3b59246b8f8 Uniform2754ChainCompactStore3Closed2752.lean 1435686
    430271405ea83a7f701ad99c038e8765417416abe3ba9db3925110a14b4bdbea Uniform2754ChainCompactStore3Bridge2752.lean 6488
    064d873b4b959fa0454ff49103d1cea5bec0791eeb700cf5f19f3f5f78cc163d Uniform2754ChainCompactStore4Closed2752.lean 1416800
    637d3ebed77269bc87b969ad10e4fcefd38684b11d1c08d3242eb3f54591f7e6 Uniform2754ChainCompactStore4Bridge2752.lean 6136
    e8bb59dc2d91e8bee7165a7b03cb756b8f24c71ea7fbae902c71646bd7187b8c Uniform2754ChainCompactStore9Closed2752.lean 911382
    b9ad635a82436a44bcec9d544acaafa4d49d35b21154eeafdd747f5b824c22d5 Uniform2754ChainCompactStore9Bridge2752.lean 11774

Each Bridge checks protos_eq for all natural indices and derives
lookup_eq and read_eq. These are queue probes. The full kernel cost
has not been measured.

### Measured source substitution

At `c3ec1f24c` run the counter with `--substitution "$TSV"` from the
repository root. Compare the twenty originals plus Grid34 and fourteen
affected profile checks with 31 Closed modules and four helpers.
The 35 old files total 90,021,639 bytes. The 35 new files total
7,719,102 bytes. The difference is 82,302,537 bytes and the projected
closure would have 460,283,764 bytes before import edits. This excludes
audit bridges that import both versions. It assumes the closed modules
replace their old counterparts. They currently coexist on the probe
branch. No claim about elapsed time or the actual integrated closure.

### Load candidate with seven lanes

For fixed a≤6 form the seven-lane natural

    Zₐ = ∑_{j=a}^6 choose(j,a) Z[j] 2^(256(j-a)).

Then lane c of Y·Zₐ is the desired coefficient whenever a+c≤6 by
the binomial argument in L. The product cannot carry at any lane,
including the unused higher ones. Its sum of coefficients is at
most Y(1)·Z(2) ≤ 3841^21 < 2^256 for the six loads. The truncated
Y and Z factors can be formed by reducing modulo 2^1792 after each
multiply. A discarded term stays in the ideal generated by 2^1792.
This computes seven packed rows for each distinct request. Read
the c lane in row a. It costs 28 weighted Z digits and seven packed
multiplications per request.

For the cache fix q and the width. The pair (p,D) has four classes
for j=1..10, with representatives 1,3,4,5. Write r=k+x≤10,
n=q-r-y-z. Use the mixed radix index
r+11(y+11(z+11(ty+2(tz+2·class)))). Successive remainder and
division recover every digit when r,y,z≤10, ty,tz≤1 and class<4.
Thus one entry is shared only when the full polynomial agrees.
In particular the cache must be reset when q or the width changes.
Keep k and x separate elsewhere. Use the new coefficient reader in
the candidate calculation only. A check on the first uniform tree
cannot certify the other trees, so retain all later Tree.test calls.

For enumeration choose representative **2** for class zero. The
arithmetic parameters at j=1 and 2 agree, but the key list at 2
allows y>0. At j=1 alone one would miss 110 requests per load.
The classes contribute 121, 891, 891, 891 distinct (r,y,z,ty,tz)
tuples per load. Use the larger key list to populate a shared cache.
The corresponding address range is [0,21296), allowing holes.

[ShrinkLoad2752](../../src/ShrinkLoad2752.lean) constructs the seven rows and proves recover_address. Standalone axioms were propext, Classical.choice, Quot.sound. A diagnostic checked 469,392 coefficients across all six loads against the original poly. At q=21 the new triangle loop took 262 ms, and the same loop with the old computation and all comparisons took 4,270 ms. These are evaluator timings only.

[ShrinkLoadCache2752](../../src/ShrinkLoadCache2752.lean) fills 2,794 entries at q=21 in the evaluator. On an empty cache, empty_reader recovers the original polynomial by Nat.sub_sub with standalone axiom propext. Only the width-16 loads from 16 through 21 populate the cache.

The [Host](../../src/Uniform2754Host.lean) probe builds one cache per
Suggest.eval and passes it only to quickStep. The original candidate
elaborator and all Tree.test proofs are unchanged. The first queued
target Load21A exercises candidate production and w0 only. Downstream
stages still require independent kernel checks.

### Full StepG probe

For q=12 and width 16 leave both bank derivations unchanged. At date
j prove checkRange 0 2002 for quickWellFormedAt with the same 21
intervals. Project each rank with checkRange_zero, use
quickWellFormedAt_sound, then reassemble by checkRange_of_forall.
The twelve cases for j now give exactly wf_ok_all. At date 11 check
scheduled 9 stateByRank9 applied to keyedAt in the same 63 intervals.
The global guardsNine implication applies after concatenation, since
no single interval is asserted to be invariant under the permutation.
The resulting guard_ok is for the original predicate and original
ranks. All four public statements use the original cell definitions.

The same argument is uniform across cells with cap 9, so only the
bank names and parameters change. It does not apply to a different
cap without a separate reverse check at that cap.

[ShrinkStepRange2752](../../src/ShrinkStepRange2752.lean) transports
the complete range. [Cell12_16](../../src/Uniform2752FinalPProductCell12_16StepGClosed2752.lean)
checks 252 date slices and 63 guard slices. The Closed namespace
keeps the probe separate from the original four theorems.

### The cap-six step without a sentinel bound

The XOR borrow test in ShrinkCarry2752 permits all 144 bits. For a
current panel P let X=P/2^576. Field i of X is pairLane at i+1.
Take M with 48 copies of 2^144−2^68 in radix 2^144 and put

    U = (X << 68) AND M.

Write L for the 144-bit field reader. For i<48,

    L(U,i) = (L(X,i) << 68) AND L(M,i) ≤ 2^68 L(X,i).

At bit t<68 of the field the mask is zero. At 68≤t<144 both sides
use bit 144i+t−68 of X and the same bit of M. At t≥144 both are
zero. Only the low 68 zero bits of each mask field are needed and
can be certified on Fin 48 once. Thus fits 144 48 U ap.2 implies
all 48 original comparisons by fits_le. This deliberately undercounts
a right side that would overflow after scaling. If fits fails, run
the old 48 tests, giving an equivalent disjunction. No monotonicity
or range premise on P is needed. Preserve the full weight, shift,
support and top checks. For padding use the existing quickPair
implication, since the older cell defines the identical pairLane.
The older guard checks stay scalar on the 462 ranks.

[ShrinkScale2752](../../src/ShrinkScale2752.lean) proves the masked scale bound. Standalone scaleMask_low uses no axioms. The other three theorems use propext and Quot.sound.

[ShrinkSix2752](../../src/ShrinkSix2752.lean) shows the cap-six comparison with fallback equals checkStepAt on arbitrary banks. It also lifts the packed well-formedness check at this cap.

[Cell6_16](../../src/Uniform2752FinalPProductCell6_16DataClosed2752.lean)
uses Fast.well in 24 slices and Fast.quickStep_eq in 122 slices.
The cap-six rank checks, guard, receipt and table endpoints are
unchanged in the Closed namespace.

### S with no added traversal certificate

For d≤3 let f = Recover.phase u q d and g = Integer.phase u q d.
Given T.test g = true, lastThree transports this check to f.
Tree.ok now gives T.read f = f. Thus for every threshold m,

    filtered m T f k = if k<m then T.read f k else f k

is f by extensionality. Consequently Tree.test (filtered m T f) t
and Tree.test f t agree for every new tree t. There is no need
to compare tree structures or to certify the threshold. The old
leaf itself checks key equality and calls the new f on a miss.
Use m=2^(23−d). On the actual keys this tests tz=0 at d=1,
ty=tz=0 at d=2, and tx=ty=tz=0 at d=3. All values in a higher
flag block bypass the old tree. At d=1 use A1 on both sides and
the old q1. Keep 64 leaf checks and 63 joins at q=20, applying
the function equality once at the root to deliver the same q1.
At later depths use the corresponding A2 or A3 after the preceding
stage has been certified. The generic argument does not assume
that any particular lookup is a hit.

[ShrinkEarlyReuse2752](../../src/ShrinkEarlyReuse2752.lean) transports the filtered old read on depths one to three. The standalone filtered_eq check used propext and Quot.sound.

[Uniform2754Load20Stage1Closed2752](../../src/Uniform2754Load20Stage1Closed2752.lean) checks the first stage on the original tree through the transported reader. The final q1 is stated with a1.

[Stage two](../../src/Uniform2754Load20Stage2Closed2752.lean) and
[stage three](../../src/Uniform2754Load20Stage3Closed2752.lean) build
the needed phase equations from the preceding checks and the original
uniform-tree tests. No later stage uses lastThree.

### Guard row traversal

The original packed test evaluates each of six 49-entry rows at 1
and at 2^1024. Compute the evaluations together. On zero entries
return (0,0). Given a at the current index and (s,w) for the suffix,
return (a+s, a+(w << 1024)). By induction from the final index,
the first component is the ordinary sum, the second the radix sum.
Formally use the same formula for the suffix indexed by i ↦ f(i+1)
and split the range sum at its initial element. The second component
uses the distributive law and the power successor identity. No size
assumptions are needed for this equality.

Map this scan over bankRows once, then apply the two original weighted
sums to the respective projections. Scan the proposed price pair
once too. The two radix checks and fits are unchanged. Mapping the
two projections commutes with the scan by List.map_map, so this
test equals test for any rows and weights. In particular a scheduled
key using it gives the same implication guardsNine. Keep the q=12,
u=16 original probe for the timing comparison.

For the implementation index the suffix by its length n≤49. Its
first index is 49−n. For n+1 the first entry is f(48−n), and
48−n+(j+1)=49−n+j since n<49. For R=1 or R=2^1024 the invariant
is therefore ∑ j<n, f(49−n+j)R^j. Split at zero and multiply
the remaining sum by R. The n=49 statement is exactly readRow.

Standalone kernel comparison on f(i)=(k+2^90)(i+1), k=0..11,
with the same closed-form answers for both evaluations. For R>1
use (49R^49−(R^49−1)/(R−1))/(R−1) times k+2^90. At one use
1225 times k+2^90. Median of three runs in milliseconds, each
without axioms, was 22.4 for two recursive power sums, 44.3 for
nested suffix functions, 18.2 for an explicit starting index and
15.3 for the length-indexed scan. Use the last. This comparison
does not include the cost of Finset or bank navigation.

[ShrinkGuardRow2752](../../src/ShrinkGuardRow2752.lean) proves equality to the original guard test through the two weighted sums and the suffix invariant.

[ShrinkGuardSweep2752](../../src/ShrinkGuardSweep2752.lean) transports the single scan through all six canonical arguments and the full schedule.

The eleven other ranked StepG probes use sweepNine. Across all
twelve probes a source comparison checked the four public declarations
against each corresponding original and counted 331 kernel reductions
per cell, including the sixteen radial subtrees. The guard and edge
banks still come from their original producers. No timing claims
follow from the declaration counts.

[ShrinkLoadAudit2752](../../src/ShrinkLoadAudit2752.lean) replays all actual key loops for loads 16 through 21 as an evaluator diagnostic. The standalone run counted 40,700 keys and 2,794 distinct rows at every load. It found no missing rows, extra rows or differing coefficients. At q=21 the cache and 1,139,600 lane reads with tag, recovery and checksum work took 1,921 ms. This is not a full module timing or a kernel proof.

### Contract metadata from one edge invariant

The seven representatives in [P1](CostTasks2752.md) can be avoided
entirely. For a bank E check just this condition over 5·3·9·5=675
addresses. At index ((s·3+r)·9+k)·5+m every edge e must have
e.a+e.b≤k+m and all shift indices below 20. Here s is the compact
shape number. This suffices for all q, all u, every state bank,
j≤10 and capN=min q 9. There is no inverse-rank premise.

Take an active core (k,x,y,m,role,older). Then k≤8, m≤4, role<3,
k+m≤8 and k+x+y+m+older≤capN. The compact shape index is below
five by its definition. Thus the selected edge satisfies the invariant.
The successor is (k+m−e.a−e.b, y+e.b, e.a, x, older). Its first
coordinate is at most eight and its total is exactly the old total,
since neither subtraction underflows. The total bound gives the
remaining q restriction on the first coordinate too.

For j=0 the active clause forces x=older=0 as required at date 1.
For j=1 it forces older=0 as required at date 2. For j=2,10 the
successor dates 3,11 have no further restriction. For 3≤j≤9
either older=0 or older=capN−k−x−y−m. In the second case the sum
is capN, so older is the residual after the first four successor
coordinates as well. This proves support in every case. Inactive
cores and out-of-range ranks pass directly. Therefore the entire
range check follows for any interval by List.all_eq_true.

Independent raw-word audit of sharedRawRankGroup found 234 populated
groups, 5,138 edges, 37,904 shifts and k+m−e.a−e.b between 0 and 8.
Use the actual materialized sharedEBank for the Lean test. Its equality
to the intended bank remains the existing producer obligation.
The frozen remainder counter reproduced SHA-256
`547a8e1c7b947fe829b420026314aada1934aac11bd58aa50cba7b71fe581218`.

[ShrinkEdgeSupport2752](../../src/ShrinkEdgeSupport2752.lean) proves successor support from the edge bound at every date through ten. The isolated proof uses propext, Classical.choice and Quot.sound.

[ShrinkMetaRange2752](../../src/ShrinkMetaRange2752.lean) derives checkContractMeta over arbitrary intervals from EdgeBounds. On isolated definitions bounded_group used propext and Quot.sound, and meta_at and meta_range also used Classical.choice.

The well-formedness proof now rewrites Bool.and_eq_true before the
projection. Its type is equality of propositions. The predicate,
theorem and all tested domains are unchanged.

[ShrinkMetaBank2752](../../src/ShrinkMetaBank2752.lean) checks all 675 addresses on sharedEBank and provides the interval theorem plus the exact cap-nine interface.

Run `python3 -I -B docs/reduction/scripts/ShrinkMeta2752.py "$NEW"`
from the repo root with a fresh destination. The generated 339
replacement files keep the original theorem names and statements.
Two runs produced SHA256SUMS digest
`9305e14e348596fb377d37893d12f2859643b62ef2f66642d8b292b9e1821790`.
The 407 cap-nine sites cover 2,444,442 positions. The theorem also
covers all 22 sites at caps seven and eight, adding 26,136 and
42,471 positions respectively. In total 429 range reductions over
2,513,049 positions become applications of one 675-group check.
Use [cap seven](../../src/Uniform2752FinalPProductCell7_16StepAClosed2752.lean),
[cap eight](../../src/Uniform2752FinalPProductCell8_16StepAClosed2752.lean)
and [cap nine](../../src/Uniform2752FinalPProductCell12_16StepDClosed2752.lean)
as probes. No original consumer has been switched by the generator.

### Sparse contract trie

For the P4 pilot use the existing least-significant-bit-first PairBank
as the address directory. A present zero pair must be stored as
.zero 0 0, distinct from .empty. At depth d count a hit only if nav
after exactly d bits reaches a .zero node. Check a subtree against a
function F, base l, stride s and remaining depth d as follows.

* At zero depth .empty succeeds, .zero a b requires (a,b)=F(l),
  and a branch fails.
* At positive depth .empty succeeds, a premature .zero fails and
  a branch requires both children with stride 2s and bases l,l+s.

For i<2^d a hit and a successful check imply get i = F(l+s·i).
At d=0 the only possible i is zero. At d+1 divide i by two,
select the indicated child, and use the induction hypothesis at
i/2. The parity decomposition of i gives exactly l+s·i.
This argument uses no uniqueness or completeness assumption on
a proposed trie.

For parallel checking, at k prefix bits assume canonTop k and
the check at each subtree nav k i, i<2^k, with base l+s·i,
stride s·2^k and remaining depth d. These imply the whole check
at k+d. Induct on k. An empty tree succeeds, and a premature leaf
contradicts canonTop. On a branch partition the checks by even and
odd i. Their bases are l+2s·j and (l+s)+2s·j, respectively.
This is precisely the pair of smaller induction hypotheses.
For cell 12/16 date 3 use k=8,d=7. Each of 256 checks visits
at most 128 full-depth leaves and skips empty subtrees.

Form the candidate presence mask by unioning one bit per contractIdx
on every supported rank and term. Build the trie by recursion to
depth 15, using mkBit on branches, .empty for unset bits, and
.zero for every requested value. The checker independently requires
a hit on every actual term and checkTermFastOk including its address
bound. Failed lookups reject even if the intended value is zero.
Unsupported ranks keep the old true branch. No mask correctness
theorem is required because both validation and lookup are checked.

On the term list, the hit lemma gives equality to the dense bank
by PairBank.build_get at each bounded address. Induct on the terms
to identify both components of termsAccFast, retaining the original
k,x,y in contractIdx. Thus a successful sparse step test with the
hit condition implies the original fast test with the canonical
dense bank. Apply checkStepFast_to_checkStep with bank equality rfl,
the rank inverse and shared_metadata. This proof never reduces
the dense bank. It has no dependency on the old public subtree
proofs, which remain available in the original modules.

[ShrinkTrie2752](../../src/ShrinkTrie2752.lean) checks only present subtrees. The isolated hit_value theorem used propext and Quot.sound.

[ShrinkTrieJoin2752](../../src/ShrinkTrieJoin2752.lean) joins all residue class audits. The isolated audit_join theorem used propext and Quot.sound.

[ShrinkTrieTerms2752](../../src/ShrinkTrieTerms2752.lean) identifies the weighted sum at every checked list with the dense sum.

[ShrinkTrieRange2752](../../src/ShrinkTrieRange2752.lean) recovers the original step conclusion from audit, metadata, rank inverse and sparse step checks.

ShrinkTriePopulate2752 generates a candidate only. The StepB2Sparse2752Defs probe checks its top eight levels for cell (12,16) at date 3.

StepB2Sparse2752Part0 through Part3 check the 256 residual tries in groups of four.

[Uniform2752FinalPProductCell12_16StepB2Sparse2752](../../src/Uniform2752FinalPProductCell12_16StepB2Sparse2752.lean) proves the original step_block_3 statement in SparseProbe using the sparse audit and all 42 rank slices.

### Share the offer calculation before reading a contract

Run `python3 -I -B docs/reduction/scripts/ShrinkTrie2752.py` for
(12,16), date 3. Stdout SHA256 is
`5706e7256810f07e6857f0292bcf4ad102339a082189c59f6b0b5935f19d1941`.
The selection polynomial is (30+31X)^(n-w)(1+2X)^w, positive at
every degree 0 through n. The only raw numerator test that can
remove a role is the split at (t,l)=(1,0). Both interior chord
numerators are positive. The script reads nonzero quota entries,
so enumerating these tuples counts exactly the required addresses.
There are 44,967 reads, 4,604 distinct addresses among 10,128 active
leaves and 32,768 positions, and 2,100 cores before shifts. Each
four-residue audit checks at most 96 present leaves. This measures
work counts only. The candidate trie still tests 32,768 mask bits.

There are 714 distinct (k,x+y,h,w) among 2,001 supported ranks.
Write R(s)=(k,x+y,0,h,w). For all q,u,rad,quota,j,s,
rawOffers q u rad quota j (R s) = rawOffers q u rad quota j s.
Indeed n and maxW are unchanged by a-b-c=a-(b+c), including
truncated subtraction. Both payment factors use x+y. No other
subexpression sees x or y separately. Force the four coordinates
to numerals via canonNat before the call, using canonNat_eq four
times. This makes calls at the same key share a syntactic argument.
Build a checker consuming one such pair of drop and terms for hit,
term bounds, both accumulators and lane checks. Rewrite the pair
by the equality above, then unfold stepAccFast to get sparseStep
by reflexivity. All lookups and bounds still take the original s.
Pointwise rewriting in checkRange gives the same range theorem.

[ShrinkTrieOffers2752](../../src/ShrinkTrieOffers2752.lean) shares raw offers at a four-coordinate key. The standalone offers_eq check used propext and Quot.sound with choose treated as opaque.

[ShrinkTrieCache2752](../../src/ShrinkTrieCache2752.lean) gives equality of the shared checker and the sparse checker as functions of rank.

[Uniform2752FinalPProductCell12_16StepB2Cached2752](../../src/Uniform2752FinalPProductCell12_16StepB2Cached2752.lean) runs the same slices with shared offers for a separate timing comparison.

### One final division for a whole contract core

This variant of ReaderTime's P5 moves the quotient and mask past
the sum of edges. Use B=2^144, U(n)=1+B+…+B^(n−1), U(0)=0.
For each edge let (T,P) be its successor, F its flat weight and
D the list of shift-weight pairs (r,w). Store or compute the pair

    M = ∑ w,    W = ∑ w B^(19−r).

Over all edges compute three natural numbers, independent of s,

    A = ∑ (F+M)T,    C = ∑ FT,    Z = ∑ PW.

Define X = Z+C U(70). For s<4 and A<B return
(A,(X / B^(19+s)) % B^48). If A≥B retain the original edgesAcc.
All stored shifts must satisfy r<20 and all 72 low digits of each
P must be ≤T. These follow from checkContractMeta and successor
well-formedness for active cores. No bound on digits ≥72 is needed.

Here is the exact invariant. Define Cut(B,d,X,A,Y) to mean

    ∃ L H, X = L+B^d (Y+B^48 H), L ≤ A U(d), Y ≤ A U(48).

Cuts add componentwise and scale by a natural, without bounds on
the total A. When A<B, both bounds are strict against their
respective powers since (B−1)U(n)+1=B^n. Division and remainder
therefore give exactly Y, even if the high parts are very large.

For any n with the first n digits of P bounded by T,
P % B^n ≤ T U(n). Induct on n by peeling off the least digit,
using U(n+1)=1+B U(n). Apply the result at n=r+s and again to
P/B^(r+s) at n=48. The last needed digit is at most 69. Splitting
twice by Euclidean division and multiplying by B^(19−r) proves

    Cut(B,19+s,P B^(19−r),T,(P / B^(r+s)) % B^48).

Indeed the low remainder scales by B^(19−r) and
B^a U(b) ≤ U(a+b) by U(a+b)=U(a)+B^a U(b). Scale by w and
add by induction on D. This proves the cut for PW with scalar MT
and the exact second component of shiftsAcc, including repeated
shifts and empty lists. Its first component is MT by the same
induction. For a flat term split U(70) first at d=19+s and then
at 48 using 70=d+48+(3−s). Scale by FT. Add all cuts by induction
on the edge list, obtaining the stated X with scalar A and output
precisely edgesAcc's second component. The original panelOnes is
U(48) and panelMask_eq_mod converts its bit mask. The argument
also covers T=0 and zero weights. Neither intermediate truncation
nor a hypothesis about non-overflow of the unused high digits
is required. In a sparse audit evaluate the core at the quotient
of the address by four, preserving all other coordinates.

[ShrinkUnits2752](../../src/ShrinkUnits2752.lean) proves the geometric sum identities and strict bound used in the cut.

[ShrinkCut2752](../../src/ShrinkCut2752.lean) proves additive and scalar closure of Cut, then exact extraction when the accumulated scalar is below the radix.

[ShrinkWindow2752](../../src/ShrinkWindow2752.lean) proves the low remainder bound and both shifted and flat windows for any radix.

[ShrinkShiftList2752](../../src/ShrinkShiftList2752.lean) turns all the shifts of a single edge into a weighted product and a mass.

[ShrinkCutCons2752](../../src/ShrinkCutCons2752.lean) adds a flat contribution and a shifted product to the tail, and identifies the original masks and repeated digits.

[ShrinkCore2752](../../src/ShrinkCore2752.lean) establishes the core cut and exact scalar for arbitrary edge lists under the digit and shift bounds.

[ShrinkConvolve2752](../../src/ShrinkConvolve2752.lean) preserves edgesAcc exactly, including the fallback for a scalar at or above the radix.

[ShrinkDigit2752](../../src/ShrinkDigit2752.lean) uses only the next date’s well-formedness and the current metadata to establish the convolution hypotheses.

[ShrinkLeaf2752](../../src/ShrinkLeaf2752.lean) identifies the full date-three leaf function, including inactive shifts and out-of-range addresses.

StepB2Convolved2752Part0 through Part3 reuse the exact sparse candidate and four-residue slices. Each slice includes all four shifts, so the quotient key is shared within a kernel check. Only the validation formula changes.

[Uniform2752FinalPProductCell12_16StepB2Convolved2752](../../src/Uniform2752FinalPProductCell12_16StepB2Convolved2752.lean) recovers the original step_block_3 using the existing StepG date-four proof, sparse reads, shared offers and whole-core products.

### A shared scalar alternative to wide multiplication

Run `python3 -I -B docs/reduction/scripts/ShrinkConvolve2752.py`.
Stdout SHA256 is
`f02b472996690babe4a9688f2a004b25a65122693cbed410bcf8da77a03e42b8`.
For (12,16), date 3, this uses the real shift and flat weights and
all requested ranks, with synthetic monotone 72-digit padded panels.
There are 49,230 edge visits before sharing and 23,744 after,
357,458 original scalar shifts and 16,563 nonempty wide products.
All 4,604 requested pairs agree between three algorithms, including
826 zeros. The maximum scalar uses 131 bits. The median of three
Python CPU runs was 393 ms direct, 339 ms wide and 181 ms shared
scalar, with weights already unpacked. This is an arithmetic test,
not kernel timing or verification of the actual successor bank.

The third algorithm uses Z' = ∑ w floor(P/B^r) over all nonflat
terms. Keep the same A and C. Apply the preceding Cut proof to

    X' = B^19 Z' + C U(70).

For each r the low s digits of floor(P/B^r) are bounded by T,
as are the next 48, since r+s+48 ≤ 70. The two Euclidean
splits give the required Cut at 19+s after scaling the low
remainder by B^19. The middle quotient is P/B^(r+s) by repeated
division. Summation, flat contributions and fallback are unchanged.
In code use shifts for multiplication and division by powers of B
and mask only once. The independent script uses C U(70) directly
at offset s, equivalent because U(70) / B^19 = U(51), and U(70)
and U(51) agree modulo B^51. There is no need to discard any
high digits before accumulating. This removes all wide products,
retains sharing across the four shifts and requires no precomputed
W. Evaluate each core once per group of requested shifts.

[ShrinkScalarCut2752](../../src/ShrinkScalarCut2752.lean) bounds the discarded digits after dividing each panel before multiplication.

[ShrinkScalarList2752](../../src/ShrinkScalarList2752.lean) forms one unmasked weighted sum of pre-shifted panels for all requested shifts.

[ShrinkScalarCore2752](../../src/ShrinkScalarCore2752.lean) combines pre-shifted sums and flat mass across all edges.

[ShrinkScalarRead2752](../../src/ShrinkScalarRead2752.lean) extracts with shifts and one mask and retains the overflow fallback.

[ShrinkScalarLeaf2752](../../src/ShrinkScalarLeaf2752.lean) gives equality of date-three leaf functions for the shared scalar checker.

StepB2Scalar2752 runs the shared scalar audit on the same candidate, rank slices and residue groups as StepB2Convolved2752 and proves the same step_block_3 statement.

### Fuse packed comparisons and current well-formedness

For generic CellCommon the proof of the cap-six panel comparison
uses no cap-specific fact. Use fits on the masked scale of the
current panel, with the former 48 inequalities as the fallback.
The implication and absorption proof give equality for arbitrary
accumulator and current pair. This is independent of any claim about
how the bank was generated or rounded.

On each rank conjoin quickWellFormedAt for the current pair and
cachedStep with that packed comparison. At unsupported ranks both
return true. At supported ranks the former implies the exact current
well-formedness check. The latter equals sparseStep by the panel
identity and cached_eq. Project both by checkRange_zero and
checkRange_of_forall. With the audited sparse bank, rank inverse
and shared metadata, sparse_range gives the original step range
and the other projection gives the well-formedness range. Thus the
same 42 slices can certify both statements at date three. The former
scalar comparison fallback preserves equality even when a current
lane needs more than 76 bits.

For cell (12,16), isolate date four from the StepGClosed probe,
certify its 21 intervals once, and use that theorem in scalarLeaf_eq.
Join the checks on the sparse candidate as in StepB2Scalar2752.
In StepG combine the two new date projections with the remaining
ten dates, retaining the fee and guard proofs. In Data use this
StepG and the new date-three step with the original other steps.
The receipt and both table types keep exactly their old parameters,
including the scalar hypothesis. This avoids a circular use of
aggregate well-formedness as an input to the new step.

[ShrinkPacked2752](../../src/ShrinkPacked2752.lean) transports the masked scale comparison to general CellCommon pairs.

[ShrinkJoint2752](../../src/ShrinkJoint2752.lean) obtains both the sparse step check and the original well-formedness range from one validation pass.

[Uniform2752FinalPProductCell12_16JointWF42752](../../src/Uniform2752FinalPProductCell12_16JointWF42752.lean) establishes date four independently in 21 slices.

[Uniform2752FinalPProductCell12_16StepB2Joint2752](../../src/Uniform2752FinalPProductCell12_16StepB2Joint2752.lean) establishes both date-three conclusions in the original 42 rank slices, with no StepG dependency.

StepGJoint2752 assembles the twelve dates. DataJoint2752 gives both receipts and the two original table constructors under the same scalar assumptions in JointProbe.

### Compact joint certificates outside date three

Consider any q≥9, j≤10 with j≠3 and any u, mask, radii, quota
and bank family. The prescribed depth is 13. For a candidate t
build the mark set and populate as before, with depth 13 and the
original contractLeaf (no convolution). Check canonTop 6. Audit
64 residual subtrees at depth 7, stride 64, base i and root
t.nav 6 i. Apply audit_join with d=7, k=6, lo=0 and st=1,
so its hypothesis is exactly the aggregate of those 64 checks.
Apply split_joint at 2002, use the sparse range implication,
checkRankInv9_ok and shared_metadata9. This supplies both original
statements under the same hypotheses, with no cross-date induction
outside the date-three dependency already described. Date three
can use the same joint rows with the convolved or scalar audit.

To reduce source bytes write stops(n,w) for positive multiples
of w up to n followed by n. An equal final pair gives an empty
range and hence true. Use checkRange_of_cuts with lo=0, proving
the ordering by reduction and the conjunction by splitting off
each left check until True. Each equality is a separate kernel
decision. This argument needs neither a custom tactic nor trusted
generation of sorted cuts. An incorrect final point cannot typecheck
against checkRange 0 n. The grouping affects checking cost only.
The final assembly uses the well-formedness projections at dates
0 through 10, the date-11 well-formedness and guard argument, and
the respective step projections. The original receipt theorem then
applies without new assumptions. Keep the dense public helper
statements available on their original paths, outside this probe.

[ShrinkStops2752](../../src/ShrinkStops2752.lean) joins separately checked slices. A standalone 2,002-rank arithmetic example with 32 auxiliary decisions checked without axioms.

[ShrinkBatch2752](../../src/ShrinkBatch2752.lean) derives both original statements for any cap-nine cell outside date three from 64 subtree checks and 2,002 row checks.

[ShrinkBatchThree2752](../../src/ShrinkBatchThree2752.lean) handles the deeper date-three bank from the preceding date-four certificate.

### Cap-nine generation and scope

Run `python3 -I -B docs/reduction/scripts/ShrinkBatch2752.py OUT`
from the repository root with a fresh output directory. Optionally
append cell names such as `12_16`. Two full runs produced identical
Lean texts and SHA256SUMS with SHA256
`ea4cf528a841c507792c39848fef27b474eeb76f49396d64a5ec42cd89dc94ee`.
The 37 cells have 407 step statements. The generator copies the
exact statement of each step_block from the corresponding old file.
The original Step and Data modules occupy 5,798,107 bytes. Their
518 replacements total 1,052,345 bytes. Charging 68,047 bytes for
41 helper sources including alternate routes leaves a projected
saving of 4,677,715 bytes. Defs is unchanged. This is a substitution
estimate, not a measured submission closure. It requires dropping the
old modules from that closure. Their public auxiliary declarations
remain on the original paths. Only cell 12_16 is committed as a probe,
under BatchProbe through the Data receipt. Kernel results are pending.

The regenerated headers explicitly bring sharedEBank into scope in each step statement. Both generation runs and byte counts above include the correction.

### Trim blocks from original jobs, without copied rows

For F2 start directly from a Job z in the support. Put
P=shelf n w T and Q=columns A P z. Instead of copying grouped
rows, decoding a second rank list and citing a table of pair
values, use

    pass z s = allowed n w A P z && Adaptive.quiet s Q
    single z s c h = Adaptive.prune s n w (compressed w z.1) Q c h.

The first conjunct checks length four and fits using the actual
grouped right endpoint. No agreement with a surrogate row or
separate domain coverage is needed because P is the actual shelf.
For any c,h the second conjunct permits Adaptive.prune_eq and
compressed_eq identifies the rank. Thus single z s c h equals
value n w A P c h z pointwise. The original quiet offsets remain
separate even inside a pair. If both passes succeed then Chain
holds on [z₀,z₁] with answer the sum of the two singles. Its safe
field is the two allowed facts. Map and sum on the two-element
list reduce result to the pointwise equalities, for any Need.

For a block and then for a tree define answer to be the left
associated sum of its child answers and support the corresponding
append. Chain.join with an equality by reflexivity proves certified
by induction. Use the original concrete route segment equality to
obtain segment, checking that patterns, right endpoints and order
are unchanged. A single child needs no join. In particular no
intermediate table or claim of equality off the demand domain is
required. For an audit bridge, given two Chains on the same segment
with the same n,w,A,T and Need, apply result at the same valid
demanded (c,h). Both answers equal the same sum and are therefore
equal. This also transports a new segment proof to the original
answer using just its demanded equality. For isolated comparison
use the original Depot, and for substitution use the Closed Depot
where the shelf is defined directly. This removes the pair and sum
tables from source. The eventual cost of reducing these answers
in numeric consumers remains to be measured separately.

[ShrinkTrim2752](../../src/ShrinkTrim2752.lean) gives the two-job chain, append law and agreement at every demanded input.

Run `python3 -I -B docs/reduction/scripts/ShrinkTrim2752.py EXCLUDED TSV OUT`
with a fresh destination. Two independent generations gave the same
516 modules, 455 blocks and 61 trees, and SHA256SUMS hash
`84ae1338461b70655554564f9af55267d5632ae0db74afeb25d509abdad1ff50`.
For 1,357 pairs the 318,095,477 bytes become 1,424,315 bytes plus
1,979 bytes for ShrinkTrim2752. The nine final consumers are outside
this count. Generated proofs have not been run through those consumers.

### First 48 entries in each F2 lane

Fix the original Early34.TrimTree900At0N48 and the generated
ClosedEarly34.TrimTree900At0N48. For every c,h with c+h ≤ n
and c < 6 the two answers agree. For Late34.TrimTree500At0N48
and ClosedLate34.TrimTree500At0N48 use c+h ≤ n and
c+h+Adaptive.loss (0,0) ≤ n instead. Both claims are restricted
to the domain of the original Chain.

In each case the two segment proofs have support equal to the
first 48 entries of the same route, and hence the same ordered
list of jobs including duplicates. The two tables must coincide
and the need predicates agree. With these identifications fixed,
the result field of either certificate reduces the same mapped sum
to its answer for every permitted pair. Use the first equality
backwards and the second forwards, exactly Direct.agree. The
comparison is independent of the choice of quiet offsets and of
how the 48 entries were grouped. No reduction of either numerical
answer at a variable argument is needed.

For the consumer-facing statement one can avoid importing the
old answer entirely. Re-express the new segment with the old
parameters n,w,table and need and the generated answer. It then
has the type required by the next Chain.join. The comparison
module importing both versions is an audit only, excluded from
the proposed smaller closure. In particular a cached build of this
audit is not a size measurement for the replacement.

The two pilot windows use sixteen blocks and two trees. Each
file matched both generations above byte for byte. Their combined
8,662,186 original source bytes become 49,230 bytes before charging
the shared helper and Depot substitutions. This measures only the
18 replaced files. The two extra ShrinkTrim audit modules compare
answers on the original domains and are outside the replacement.
There are 164 axiom reports in the generated files and two more
in the comparison modules. Queue validation is pending.

### One power per nonempty pruned sum

In the direct endpoint evaluator write B = 32400, N = n−c and
m = h+1−s, using natural subtraction. Keep Adaptive.prune's
pair f exactly, including the three key applications. Define
d f = choose(h,f) · (↑(pair f).1 − ↑(pair f).2) in ℤ.
The two natural sums combine by Fusion.diff and the cast of a
product. Thus the target is scan m (fun f => B^(N-f) * d f).

For any signed sequence g put H 0 = 0 and H (k+1) = B·H k + g k.
The precise induction for every m ≤ N+1 is

    scan m (fun i => B^(N-i) * g i) = B^(N+1-m) * H m.

At zero both sides vanish. For k+1 ≤ N+1 we have k ≤ N, hence
N+1−k = (N−k)+1 and N+1−(k+1) = N−k. Substitute the previous
prefix, expand the successor power, and distribute B^(N−k).
This proves the step regardless of signs. The length condition
matters because truncated subtraction would otherwise leave a
power of one on successive terms. For example N = 0, m = 2,
g 0 = 1 and g 1 = 0 give 1 on the left and B on the right.
The Chain domain c+h ≤ n gives h ≤ N and m ≤ h+1 as needed.
Return zero immediately at m = 0. The result then equals prune
on this domain without needing quiet. Quiet remains part of pass
when using single_eq to identify the original job value.

For a syntactic count take s from each of the 48 pass statements
per lane, and sum m and the indicator m>0 over each offset and
0 ≤ h ≤ 34−c. For c = 0 through 5 in Early this gives 145254
terms and 8988 nonempty sums. For c = 0 through 34 in Late this
gives 334738 and 28094 before the extra need restriction. This
changes one power per term to one power per nonempty sum plus
one multiplication by B per term. These counts ignore sharing
and do not establish a kernel speedup. As a separate arithmetic
check, for 0 ≤ h ≤ N ≤ 34 all 7770 nonempty prefixes agreed
with g i = choose(h,i) · (−1)^i · (i³+N+1).

[ShrinkHorner2752](../../src/ShrinkHorner2752.lean) uses signed digits, a zero-length fast path and the original pruned summation domain. The short_value bridge requires pass and the triangular bound.

### Separate natural accumulators

On a standalone synthetic test, signed Horner took 403 ms against
100 ms for two natural sums. Both checked the same integer with
only propext. For j from 0 through 47 use n=h=34, c=0, s=j%6,
take pair i = (2^1568 div (1+i+j), 2^1568 div (36−i+j)) and
literal weights choose(34,i). Sum all 48 answers. This isolates
the accumulator and does not evaluate actual jobs.

Keep the induction above separately in ℕ for each coordinate.
For x : Nat → Nat let Hx 0 = 0 and
Hx (k+1) = 32400 * Hx k + choose(h,k) * x k.
Then for m ≤ N+1,

    natSum m (fun i => choose(h,i) * 32400^(N-i) * x i)
      = 32400^(N+1-m) * Hx m.

The same successor equalities of exponents apply. Distributivity
and the commutation of choose(h,k) with the current power suffice.
Apply this with x i and y i the two coordinates of pair i, cast
both results separately to ℤ and subtract. This keeps signs out
of the recurrence itself. An identically zero prefix needs no
special casing to prove the result.

[ShrinkNatural2752](../../src/ShrinkNatural2752.lean) proves separate_value with the same pass and triangle conditions. Rotating all three checks in the synthetic test gave type-checking times in ms of 85.3, 304, 77.4 for separate, 101, 108, 106 for the original and 414, 490, 419 for signed. All used only propext. The median improved with natural coordinates but one trial was much slower. Keep the pilot unchanged until a full endpoint measurement.

### F2 full support and comparison at all nine roots

Use the exact jobs and offsets of each existing block and the
same support concatenations in the same order. For each of 500,
501, 502, 503, 511, 512, 513, 523, 900 let u be the entire list
Adaptive.SupportK.routes and y the sum of the direct child answers
bracketed to the left. The child spans must form a partition from
zero to the original route length, including the final short block.
Concatenating their certified statements by Direct.append gives
Chain n w A T D support y. A definitional equality support = u
proves ready for y. The same argument works one level deeper for
the two intermediate 384-entry trees. It proves the exact support
rather than just the number of jobs.

For 900 use A = 179, the lookup table and c < 6. For 5ij use
A = 56, the trim table and c+h+Adaptive.loss (i,j) ≤ n.
On c+h ≤ n and the corresponding predicate, the two ready
statements force y c h = answer c h by Direct.agree. Here answer
is out34 in the early case and the old grid lookup at (i,j)
in the late case. A second useful statement is independent of
the old proof. Given an equality to any target function on that
domain, rewrite the result field of ready by it and keep the safe
field to obtain the original Chain conclusion for the target.
This separates verification of the numerical interface from the
composition of the 516 certificates. The comparison using old
ready is an audit and cannot be used to claim independent closure
of the old numerical interface.

Route 500 covers 184 jobs. Its 26 additional archived files (16,753,280 bytes) become 71,581 bytes plus 1,949 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 238 axiom reports.

Route 501 covers 368 jobs. Its 70 additional archived files (44,844,211 bytes) become 193,342 bytes plus 2,681 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 635 axiom reports.

Route 511 covers 184 jobs. Its 35 additional archived files (22,323,770 bytes) become 96,548 bytes plus 1,949 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 320 axiom reports.

Route 513 covers 346 jobs. Its 66 additional archived files (41,774,819 bytes) become 181,725 bytes plus 2,681 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 598 axiom reports.

Route 503 covers 426 jobs. Its 81 additional archived files (51,654,010 bytes) become 225,217 bytes plus 1,595 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 735 axiom reports.

Route 512 covers 330 jobs. Its 62 additional archived files (39,725,419 bytes) become 172,396 bytes plus 2,498 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 569 axiom reports.

Route 502 covers 406 jobs. Its 78 additional archived files (49,451,070 bytes) become 215,489 bytes plus 1,595 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 702 axiom reports.

Route 523 covers 286 jobs. Its 54 additional archived files (34,354,358 bytes) become 149,649 bytes plus 2,315 bytes for the full root. The separate comparison is 1,027 bytes. The new modules request 494 axiom reports.

Route 900 covers 184 jobs. Its 26 additional archived files (8,552,354 bytes) become 69,138 bytes plus 1,844 bytes for the full root. The separate comparison is 981 bytes. The new modules request 238 axiom reports.

### Combined count and consumer boundary

At a2e1806bc all 516 closed files still match the previously
recorded generator digest byte for byte. There are 4,648 axiom
queries in them, 27 in the nine direct roots and 20 in the eleven
audit modules. The latter occupy 10,905 bytes. The roots occupy
19,107. With the shared 1,979-byte helper the counter in
`--substitution` mode now charges 1,445,401 bytes against 318,124,208
for 525 original files. The 35-file set and these 525 names are
disjoint. The joint estimate is therefore 143,604,957 bytes, still
well above 32 MiB. This is a conditional substitution count. It
does not charge any additional numerical proof needed below or
retained dependencies of the old proofs.

For the final audit, let E be the 900 original theorem and
Lij the 5ij original theorems obtained via transfer. The latter
eight, in order 00, 01, 02, 03, 11, 12, 13, 23, give
LateChains 34 1024 Early34.grid by the constructor used in
Completed34. Each late target unfolds to the corresponding
Cap.lookup. E has type EarlyChain 34 1568 Early34.grid out34
because the moved grid agrees by unfolding. Then checked34 E L
gives MixedUpper and the same numerator identity on c < 6,
c+h ≤ 28. For an independent proof replace each use of the
archived original by transfer applied to the numerical equation.
Thus the remaining interface consists of nine pointwise equations
restricted to the stated domains. The audit itself retains the old
route proofs.

[ShrinkTrimInterface2752](../../src/ShrinkTrimInterface2752.lean) takes exactly the nine equations on the required domains. [ShrinkTrimConsumerAudit2752](../../src/ShrinkTrimConsumerAudit2752.lean) discharges them from the comparison modules. The independent numerical proof is still outstanding.

### Independent root checks by row and prefix

For functions x,y : Nat → Nat → Int, let row x y c m check
equality for h in range m. Let panel x y N cs check
row x y c (N+1−c) for each c in cs. Use natural subtraction.
Then panel x y N (range C) = true is equivalent to

    ∀ c h, c < C → c+h ≤ N → x c h = y c h.

Forwards, use List.all_eq_true twice with c < C and h < N+1−c
and eliminate decide. Backwards, range membership implies both
bounds, so the target equalities supply every Boolean. This works
even for c > N because that row is empty. A list of rows may be
split at any index by List.take_append_drop and List.all_append.
For horizontal splits use the same argument on range m with a
checker accepting a list of h values. Empty slices and splits
past the end need no special treatment.

For 900 take C = 6, N = 34. For 5ij take C = 35 and
N = 34−loss (i,j). The two inequalities c+h ≤ 34 and
c+h+loss (i,j) ≤ 34 imply c < 35 and c+h ≤ N. In the other
direction each loss is at most four, so these ranges introduce
no new tests. In route order 500,501,502,503,511,512,513,523,900
the exact counts are 630,595,561,561,528,528,496,496,195, in
total 4590 cells. Instantiate x with the direct answer and y
with the grid lookup or out34 used in completed34_of_direct.
Hence all nine panels suffice for that result independently of
the old Trim proofs. A single row prefix only certifies its own
cells. As an initial cost probe take c = 0, h = 0 for both 500
and 900, where every job with a positive quiet offset contributes
the empty sum, and only f = 0 contributes otherwise.

[ShrinkTrimPanel2752](../../src/ShrinkTrimPanel2752.lean) proves the split and shape lemmas. [ShrinkTrimPanels2752](../../src/ShrinkTrimPanels2752.lean) reduces the consumer to the nine Boolean checks. [ShrinkTrimOrigin2752](../../src/ShrinkTrimOrigin2752.lean) probes only one cell of each of two panels using the moved grid and out34.

### Generating fixed row slices

For a selected route and c, partition range (N+1−c) in ascending
order into consecutive lists of at most b elements with b positive.
A leaf certifies cells x y c hs = true by kernel reduction. A node
for a ++ b combines the two proofs by List.all_append. Inductively
the final list is the original range since the slices start at
zero and each next start is the preceding exclusive end. The Lean
type of the final row uses range, so an omission, a duplicate or
a permutation would fail the conversion even if every leaf passed.
An empty row uses the empty list certificate.

A certified row for c and a panel for cs give a panel for c :: cs
by List.all_cons. Starting at the empty list and adding rows in
reverse order gives exactly range C. This makes partition size
irrelevant to the theorem. A generator should additionally check
that the flattened ordered pairs are exactly the intended triangle
for every route. Packaging several row proofs in one file changes
neither the count nor the induction. A last module supplies the
nine panels to completed34_of_panels. None of these generated
certificates may call an archived Trim comparison.

Run [ShrinkTrimSlice2752.py](scripts/ShrinkTrimSlice2752.py) with
`--out DIR` for a fresh output directory. With no destination it
checks coverage and prints the metrics and SHA256 of SHA256SUMS
without writing files. For the default width and batch of four
the output is

    9 routes, 286 rows, 4590 cells, 84 modules, 378371 bytes
    3a9055edef2ad7632622cdc6a7c4039e5b79ec621e81e188c99bbb77e58300a1

Setting both options to 1, 8 or 35 yields the same ordered cells
in 296, 51 or 19 modules respectively. The default last group
for 500 covers the three rows c=32,33,34 with 3,2,1 cells. It
includes the smallest nonempty row and needs no original Trim
tree proof. Generation alone does not validate a numerical leaf.

[ShrinkTrimSlice2752](../../src/ShrinkTrimSlice2752.lean) supplies cells_append, panel_cons and panel_nil. The first six independent cells use [the last three rows of 500](../../src/ShrinkTrimB500At32Slice2752.lean).

The remaining 83 modules complete the default layout. Two generations matched byte for byte. A second parser recovered all 286 row indices and the exact multiset of 4590 required cells from the Lean statements. The 84 modules include 1546 axiom reports. With Panel, Panels, Slice and Interface they cost 387,346 bytes. Replacing the 1435-byte Completed34 by this interface changes the conditional estimate to 143,990,868 bytes. This projection still assumes compatible substitutions for shared dependencies. The kernel checks are pending.

### Degree 28 consumer with the degree 34 tables

ChainRimAccepted uses only the second projection of completed34.
Keep the degree 34 tables, ranks and coverage exactly as they are.
For this consumer we can shrink the domain on which output agreement
is required. This does not supply MixedUpper.

For any M ≤ n, T,U and charged support R, prove

    Adaptive.needs M T U → c+h ≤ M →
      Adaptive.run n 179 R T c h = Adaptive.run n 179 R U c h.

Inspect the piece at f ≤ h and i ≤ c+f. Its multiplier uses full n,
unchanged on the two sides. The only varying factor is message at
i,h−f. Since i+(h−f) ≤ c+h ≤ M, message_radius at M applies.
Sum over i, f and R. In fact M ≤ n is unnecessary for this equality.

Take M=28, n=34. On each active sorted cut v require the direct
late answer to agree with Cap.lookup 3 34 Early34.grid v only when
i+j+loss v ≤ 28. This suffices for needs 28 (Cap.later 34)
(Cap.lookup 3 34 Early34.grid). Indeed the direct ready theorem
and the corresponding coverage give the value at i,j by table_ok
since the degree 34 hypothesis follows. Cap.block_congr and trim_eq
identify its input using only indices r+s ≤ i+j. Compose with the
restricted check at this pair. No calls outside this radius need
the proposed lookup equality.

For (c,h) in leftToCheck 28 we have c < 6 and c+h ≤ 28. Apply
Cap.numerator_eq 34 and the run equality above to the charged
early list. The two plain_eq results use the symmetry of Cap.later
and of the sorted grid. Apply table_ok to the direct early ready
certificate and coverage. Only here use agreement of its answer
with out34 at (c,h). Multiplication by (1020·32400²)^(78−34)
and agrees28 give the required numerator. Finally fillD2 supplies
all c < 6 and c+h ≤ 28. By priceEq the resulting identity gives
finalPrice, and mixAgree extends it to every net of length k when
c+k ≤ 28. For a row, active labels and their complement sum to
the number of owners, which is bounded by 28. Rewriting the row
sum in bestIff therefore yields the same accept implication.

The eight late counts are 435, 406, 378, 378, 351, 351, 325, 325.
The early list has 134 entries by left_card. Of the original 4590
cells this leaves 3083. Over the same 2714 jobs, summing
max(0,h+1−s) with the actual per-job offsets gives 14,293,686
iterations on the original domains and 7,728,756 on the restricted
ones. This counts summands before sharing. It says nothing about
time per summand or the fixed cost of pass.

[ShrinkTrimWindow2752](../../src/ShrinkTrimWindow2752.lean) proves run_window with independent degrees and numerator_window from restricted late and early certificates. It uses the same degree 34 constants as before.

[ShrinkTrimRestricted2752](../../src/ShrinkTrimRestricted2752.lean) uses a filtered early row and late panels of radius 28−loss. [ShrinkTrimWindows2752](../../src/ShrinkTrimWindows2752.lean) instantiates all nine direct roots and yields the second projection required by priceEq.

Use `--window` with the slice generator for 238 rows and 3083 cells.
Two runs yielded 76 modules and 275,868 bytes. The SHA256SUMS
digest was `c38e71da7a564067c5654bd316d50b8145f021ba022ff8ba86f5735cec73cae8`.
A separate parser recovered exactly the specified 3083 ordered
pairs with their route identifiers. The generated modules include
1103 axiom reports. [TrimDegree.accept](../../src/Uniform2754ChainRimAcceptedClosed2752.lean)
uses the resulting identity in priceEq and the original acceptance
argument. The full degree 34 proof is separate. Both sets of
numerical checks await kernel validation.

### Exact bank elimination

The eight Exact banks entries in ExcludedRoute2752 contain 128
literal lists. There is no need to introduce that many separate
replacement definitions. In the five producers one, double,
shutTarget, shutSide and lag, the archived bank_eq proves

    ∀ p : List Bool, bank p = data p.

The explicit clauses cover all sixteen four-bit patterns and the
fallback computes data p on every other length. Use data itself
as the new bank. The same equation now follows by reflexivity.
The evaluation statement follows by the same rewrite and the
existing packedAB_eval or corresponding weighted theorem.
A bridge to the original bank follows by symmetry of its bank_eq.
This keeps the order and multiplicity of terms, even where
different bit patterns give duplicate results.

For AB the corresponding equation is abLookup_compute. Define
abLookup by computeAB. For Compress set abCompressed bits to
abCompact (abLookup bits). Its old and new results agree by
abCompressed_compact and congruence of abCompact applied to
abLookup_compute. Keep the proof about weighted sums of the
compacted list. For Reduced the input is four Bools and the
lookup result contains a private structure type. Replace lookup
by raw and keep the projection calculation in quickRanks_eq.
Compare the two observable List RankAtom outputs by transitivity
through fastRanks rather than identifying separately declared
Basis types. None of the equalities compares mere list lengths.

This is a producer substitution only. The sum of source sizes
does not measure numerical evaluation cost, and any consumer that
reads individual literal names needs a formula there as well.

The eight direct bank producers reduce 2,467,184 bytes to 12,375 before their audit. [ShrinkBankAudit2752](../../src/ShrinkBankAudit2752.lean) compares the five selectors, AB lookup, the weighted compressed sum and the reduced rank list. The lag comparison proceeds by induction over the input with the preceding bit generalized. All eight old dispatches have sixteen entries. Kernel results pending.

### Eliminating the scale pair caches

For every natural H and B : Bank H the exact statement is
`B = initial H`. Apply Subtype.ext to the equality of functions B.property,
since the right projection is definitionally rows [H,H-1]. This compares
the entire lookup, including cuts outside the packed tables. Thus at any cut
u and any K : Bank (H-2) we have
`jobs (initial H) (initial (H-2)) u = jobs B K u` by replacing B and K.
This is ordered list equality with both signed histograms intact. No
sorting invariant or extensional equality of the final sum is needed.

Use initial at heights 9, 7, 5, 3. For the first pair use cut 00. For the
second use 00, 01, 02, 03, 11, 12, 13, 23. Define the nine lists directly
by jobs. In a separate audit module compose the preceding identity with
each old list equation, then apply congruence of length to recover the old
counts. These length checks depend on the original imports and measure
compatibility only. The current Stream module reaches ScaleBanks via Replay,
so removing the four pair caches from its closure also requires redirecting
that dependency. The thirteen original files total 686,159 bytes.

The direct modules occupy 510 and 1,745 bytes. The separate 3,778-byte [audit](../../src/ShrinkScaleAudit2752.lean) checks all four banks, nine ordered lists and nine lengths. The 33 theorem reports await the kernel.

### Scale deployment boundary

There are 24 edges into the thirteen files from 21 consumers. The four
bank edges all start at ScaleBanks. Replace those imports with one module
defining the same four public names as aliases of ScaleDirect.bankH.
Redirect the twenty job edges to one interface retaining the ScaleFront
import and the nine public job names. For public B, K use
`(ScaleDirect.jobs_initial B K u).symm` to prove the old equation
`jobs B K u = namedJobs`, where namedJobs unfolds to the direct producer.
This proof works on either side of the ScaleBanks edit. The required
lengths at 900, 501, 502, 503 are respectively 456, 656, 672, 684.
StreamCell independently evaluates 500. Check all nine lengths directly
with kernel reduction so none depends on a retired list.

The two interfaces are replacement-only. Each exports names intentionally
shared with the corresponding originals, so keep them out of the comparison
modules. In a deployment remove all 24 edges together. Private sources must
be redirected before they are overlaid. No change to a caller body is
planned. A consumer that evaluates a chunk may pay extra time recomputing
lists, so successful length probes alone would not validate deployment.

The [bank](../../src/Uniform2754RimArithmeticScaleBankInterface2752.lean) and [job](../../src/Uniform2754RimArithmeticScaleJobInterface2752.lean) interfaces add 415 and 2,858 bytes, bringing the proposed deployment to 5,528 bytes before import-line edits. Submit each separately to keep comparison names distinct. All 18 interface theorem reports are pending.

### B2 compatibility with direct profile rows

Take any rate function B, any columns C and any natural V. Write H for
`∀ x : Fin 9, test B C x.val 1 = true` and W for
`wideTest q B V = true`. The exact statement is

    layer q B C V = Free2752.layerFree (retained C) B.

Unfold the left hand side through packed, use memoEq, then checkLookup H
and carryEq W. The remaining directOrWide expression is the expansion of
the right hand side by memoEq. In particular, given two checked pairs for
the same B and q and equality of their retained functions, their layers
agree. The two sets of tests do **not** by themselves imply equal picks.
C identically zero passes every local test. For B identically zero, a
second C with a single 1 at x=y=z=0 also passes but retains k=0 there.
Even coherence can be added to this example by setting all three low
digits to 1. A proof comparing picks must cover the full function or
restrict its conclusion to the tested box.

For a candidate use the stored selection bit at 6*((9*x+y)*9+z)+k.
At x,y,z below nine put B false f k x y z + 1 in digit 3*k+f if selected,
zero otherwise, for k below six and f below three. Outside this box return
zero. For the wide number, use B true f k 0 0 0 at 3*k+f for k≤q. Reject
any digit ≥2^208. Pack a finite sequence by starting at zero and adding
the low digit to the remaining word shifted left 208 bits. Induction on
the sequence gives the low remainder and shifted tail, so taking digit
3*k+f recovers that entry. A selected digit is nonzero. Retain the
original coherence check, all local test slices and the wide test. The
preceding equality then permits an audit against the uncached rate with
the new pick. Equality with the original layer additionally requires
the original tests and pick comparison. These statements are independent
of the implementation of B, including which Verified profile supplies it.

Run [ShrinkPicks2752.py](scripts/ShrinkPicks2752.py) with the excluded
source directory and excluded.tsv from ShrinkExcluded2752. Optional third
argument writes the masks to a fresh file. The 198 parents (9 stage,
189 trimStage) have 202,493 selected rows, each with all three digits
nonzero. All other triples are zero. The 208,484-byte mask transcript has
SHA256 `49441b1542a4f6e1318f9d1953f229f045e52fa6521541bc955800b70a74dd3e`.
This checks the old literals and their dimensions, not the raw prices.

[ShrinkPicks2752](../../src/ShrinkPicks2752.lean) removes packed data after both tests and compares checked layers under an explicit equality of picks. Two reports pending.

### Two isolated B2 pilots

Fix the input to each parent, so source and raw are definitionally the
same as before. Use Run17B10 (stage) and Run28B4 (trimStage with the
existing Run28B5 input). This isolates the effect of changing the stored
column representation. At each x, define a Boolean checking, for all
y,z<9 and all 18 digit positions i, that the proposed digit at i is
strictly below 2^208. Use i/3 as k, i%3 as f. On the wide input check
the same strict bound over 3*(q+1) positions. These are additional
guards. Local comparisons still use the original test and original
slices, including empty columns. Construct each list of digits as a
function of the index and implement the sum of shifted terms by
recursion on its length. At n+1 add digit n shifted by 208*n to the
first n terms. This is the same finite base expansion by distributivity.

In each pilot derive the all-x test from the slice comparisons via cut
and the bounds on Fin 9. Apply uncached to get the result with the
generated pick and no column lookup. To compare to the original
result, take the original tests and equality of the full pick functions
as premises and use same_layer. The measured payload and width checks
alone do not discharge this final pick equality.

[ShrinkRun2752.py](scripts/ShrinkRun2752.py) takes the excluded directory, mask transcript and a fresh directory. Two runs produced identical 18-file trees of 12,537 bytes. The SHA256 of the ordered file digest manifest is `b728ba56f009baa633359881f104e04b33ffe32d623f5dd2028b7c97990c3de7`. The two parents shrink from 578,826 to 3,303 bytes plus the 996-byte [shared packer](../../src/ShrinkMaskColumns2752.lean). The two comparisons with the old results are conditional as specified above. All 32 theorem reports are pending.

### Unconditional pilot comparison

Prove equality of the full columns, a stronger condition than equal
retention. On x,y,z<9 compare the two packed naturals directly by
nine closed checks indexed by x, each ranging over 81 pairs. This also
compares all high bits. For any natural x either x<9 or x=t+9. In the
second case the original literal dispatch returns zero, as does the
explicit box guard. For small x and large y specialize x to one of
0 through 8, and for small x,y and large z specialize both x and y.
All remaining default equations have a variable plus nine in the
first large coordinate. This needs no assertion about test results
outside their domain. Split three times and use function extensionality.
A separate natural equality compares the two wide numbers. Substituting
both equalities under layer proves equality of results since raw is
unchanged. Neither side needs a price bound for this comparison.

For the actual proof consumers also use digits to derive bounded via
layerBound, and localOK and broadOK to derive below via layerLe.
Use firstPlan and stageLe for Run17B10. At Run28B4 retain the previous
Run28B5.below and Run28B5.bounded, and use trimLe at step 6. This yields
the exact result under the new schedule without any assumption of
equality to an old result.

[ShrinkMaskAudit2752](../../src/ShrinkMaskAudit2752.lean) compares three-dimensional columns, including all defaults. The small standalone check reported [propext, Quot.sound] for both nine and total, with a 425,099,264 byte sampled peak. Queue validation pending.

[ShrinkRunAudit2752.py](scripts/ShrinkRunAudit2752.py) takes a fresh output directory. Two identical runs yielded 22 modules with manifest SHA256 `b2a813f608ed1407806f3f8f8121acf9d952b20d8dfb05712fcf5189bf1f35de`. Each Total module states unconditional equality for offers, enormous and result. The two Consumer modules use localOK and broadOK. The 28B4 pilot still imports Run28Done for the previous schedule and bounds. This tests a single stage. All 28 theorem reports are pending.

### Chaining the new B2 producers to ReplayBound

For each q from 7 through 28, construct the nine stages in descending
order b=10 to 2, with m=10-b. The induction invariant at the entry to
stage b is Below (play K q D m) source and, for b<10, Bounded source q.
At the first stage use beginPlan and firstPlan, and discharge the
conditional bound from b=10. The exact Verified instance for this stage
gives a comparison to raw by stageLe for q=17, trimLe otherwise. Apply
layerLe with the slice checks cut at each x and the wide comparison,
updating the schedule by slot K b offers. Apply layerBound using
coherentOfCheck digits. This is precisely the invariant for the next
stage, with m incremented and result as source. The updated schedule
does not require any equality with the old schedule. At b=2 the three
opening checks at widths 16, 32 and 64 complete ReplayBound q with
the resulting nine-step comparison and the original D.

For this test use the direct ClosedProfile definitions and Verified
proofs, and new names for every Run module including every X slice.
Keep every original test and add guarded width checks for the written
digits. Confirm the generator independently on all q. Only the two
pilot chains q=17 and 28 are needed for the first end-to-end probes.
These use functions at kernel reduction time. A compiled evaluator
would also need caching across layers for efficient replay.

[ShrinkRunChains2752.py](scripts/ShrinkRunChains2752.py) takes the excluded directory, the mask transcript and a fresh output directory, optionally followed by q values. Two runs for all q matched, with sorted digest manifest SHA256 `aa764631eab8aa24444dc1c35a26d4bdc8a11f63b2382d55a2c3ad356e9bb33e`. The 920 original files occupy 42,033,500 bytes. The new 920 occupy 923,036 plus 996 shared. [ShrinkRunVerify2752.py](scripts/ShrinkRunVerify2752.py) takes the excluded and output directories. It decoded 76,378 columns by repeated division, matched 202,493 picks at all three flags and verified slice coverage and 66 opening statements. No raw rate evaluation is claimed. The 17 and 28 pilots are a byte-identical subset with manifest `42f869b60370773c6af5ee57298e09704bb54bc3ad177bb0b3a24bdf58190c6c`, 111 files and 97,240 bytes replacing 4,652,514. All 252 reports are pending.

### Staging B2 without repeated column generation

For a ternary function C on naturals let the array entry at i<729 be
C (i/81) ((i/9)%9) (i%9). Read entry 81*x+9*y+z for x,y,z<9,
falling back to C x y z otherwise. The exact statement is
`(materialize C).read = C` by function extensionality. In the box the
index is at most 728 and division with remainder recovers all three
coordinates. For misses the claim follows by definition. Preserve the
array length in the structure so that no unchecked indexing is needed.

At each stage materialize the proposed columns using the current raw
rate and pair the array with the wide word. Apply the original layer to
the read function, raw and that word. By the read equality this is the
original generated result for every q, mask and raw, including inputs
outside any tested box. Thus replacing any stage preserves the next
one by congruence even before the numerical guards are checked. In a
compiled evaluation bind the structure once and reuse it. A synthetic
workload timing this lookup measures the storage strategy only.

[ShrinkMaskCache2752](../../src/ShrinkMaskCache2752.lean) implements the array and proves staged_eq. A standalone Lean interpreter benchmark generated a column by folding 18 digits left, with digit i equal to (x+13y+37z+1+i)^15 modulo 2^208. It summed all 18 digit reads at each of 729 positions, printing the checksum before sampling each clock. Direct times were 266, 267 and 272 ms versus 31, 32 and 30 ms including materialization. All six sums were 944766577592116816258346067875222612002881. The observed process peak was 438,632,448 bytes. This measures synthetic repeated lookup only. The standalone read_materialize reported [propext, Classical.choice, Quot.sound]. Both integrated reports are pending.

### Checking a generated sheet once

Let R=2^208, d a natural sequence, d' i=d(i+1), and P(d,n)=pack d n.
The low-first recurrence is P(d,n+1)=d(0)+P(d',n)*R. At n=0 both
sides equal d(0). The successor adds d(n+1)*R^(n+1) to both sides
by distributivity. Assume fits d n = true. For any i<n the exact
statement is (P(d,n) >>> (208*i)) % R = d(i). Induct on n with d and i
general. When i=0 use the recurrence modulo R and d(0)<R. For i=j+1
first divide by R, which yields P(d',n-1) at length n since d(0)<R.
Then divide by R^j and use the induction hypothesis with the restricted
bound. Both divisions are natural floor divisions and associate by
multiplication of positive denominators.

In the 9-cube and at k<6, f<3, recover the digit at 3*k+f. It is either
zero on an unselected row or B false f k x y z + 1 on a selected row.
Thus the original test B offers lo n is true for every slice inside
the cube with fitsSlice true. If digit zero at k is nonzero, every
flag there is nonzero, so the nine single-column bounds imply
coherentCheck offers = true. Likewise wideFits implies wideTest for
all k≤q because 3*k+f < 3*(q+1). All implications use actual digit
bounds. Dropping strictness fails with the one-digit sequence d(0)=R,
whose stored residue is zero. The purpose is to preserve the test
statements while avoiding second evaluation of raw during each test.

[ShrinkMaskDigit2752](../../src/ShrinkMaskDigit2752.lean) proves pack_low and recover_digit. The small standalone check reported [propext] and [propext, Quot.sound] respectively at 419,823,616 bytes sampled peak. Integrated checks pending.

[ShrinkMaskTests2752](../../src/ShrinkMaskTests2752.lean) derives wideTest, digit agreement, test and coherentCheck. The four standalone proofs with the preceding digit lemma as a parameter each reported [propext, Quot.sound]. Peak sampled memory was 438,599,680 bytes. Integrated reports pending.

### Reusing every slice bound at the consumer

For lo≤x<lo+n the implication
`fitsSlice mask B lo n = true → fitsSlice mask B x 1 = true`
uses j=x-lo, the in-range index of the larger test. The sole index of
the singleton test is zero. Thus lo+j=x+0, and the entire two-coordinate
Boolean at that position transfers without changing B or the mask.
At each stage use the original disjoint slice partition of [0,9) to
discharge this premise for every x. Apply coherent_of_fits once at the
consumer. Each part statement follows from the corresponding slice
bound by slice_of_fits, and broadOK follows from wideFits by wide_of_fits.
All three opening inequalities and all steps of the induction to
ReplayBound remain unchanged. Only the width propositions and openings
need closed numerical evaluation. In particular no new parent imports
a slice of its own output.

[ShrinkMaskCut2752](../../src/ShrinkMaskCut2752.lean) isolates the requested singleton at x-lo. The standalone fits_at reported [propext, Quot.sound] with sampled peak 422,723,584 bytes. Integrated report pending.

[ShrinkRunWidth2752.py](scripts/ShrinkRunWidth2752.py) takes a generated chain directory and a fresh output directory. Two full runs matched with manifest SHA256 `449500a52ccddd5f60100049ba70fdb640c768549893cd0ca895c437acf79556`. The width version uses 220 modules, 795,428 bytes before shared helpers and 918 numerical evaluations instead of 1,968. After normalizing the namespaces all 2,386 theorem headers match. The pilot subset occupies 79,071 bytes, with SHA256 `32a8e185911864da2122cb5a1cc2744397a620a84f4898af02e293b3090eeb39`. There are 101 numerical evaluations versus 214 for the independent comparison. All 252 integrated reports are pending. A reduction in proof count alone does not establish a timing improvement.

### Small kernel cost check for the B2 guards

Use the Run17B10 and Run28B4 masks with B w f k x y z =
(2+x+13y+37z+f+3k)^15 in a standalone file. Keep the original definitions
of pack, fitsSlice, offers, test and coherentCheck. With the Lean profiler,
measure each separate decide +kernel proof on all nine x values.
All six proofs reported no axioms.

| Mask | fitsSlice | test | coherentCheck | Sampled process peak |
|---|---:|---:|---:|---:|
| 17B10 | 1.49 s | 1.67 s | 1.67 s | 847,691,776 bytes |
| 28B4 | 1.63 s | 2.57 s | 2.36 s | 1,077,018,624 bytes |

These are single observations on synthetic prices with real selection
patterns. The earlier chain evaluates all three tests, while the new
chain evaluates the first and derives the other two with the general
lemmas. The test does not include the real raw evaluator, the wide
word or the time to apply those lemmas.

### B4 high sheets

Start with Q30B10 and Q30B9, 744,582 and 743,670 bytes. Use the S2
candidate producer already implemented in ChainCompactHighFast. The
first sheet uses buildFast 16 10 30 8 (terminal 30), the second uses
buildFast 16 9 30 8 (Compact.output 10 first). Mathlib's existing eval%
is only for producing candidate data. Every check remains a kernel
comparison and no theorem assumes a specification of buildFast.

For a sheet (L,T,W), replace localWords i by L[i]?.getD 0,
tailWords i by T[i]?.getD 0 and wideWord by W. Keep read208, read416,
output and tails verbatim. For the audit independently prove that
(L,T,W) equals the triple of the old local table mapped over range
(6*YC b), the old tail table mapped over range 6 and the old wide word.
This is decidable equality of two finite lists and one natural.

For any f : Nat → Nat vanishing from N onwards, the zero-default read
of (List.range N).map f at i equals f i. If i<N the optional lookup
returns some (f i). Otherwise write i=t+N and use the zero default on
both sides. Each original dispatch at t+N reduces to zero by its last
clause. Applying this lemma to both tables yields equality at all
natural indices, including misses. By substituting the three lookup
equalities, output and tails are identical at all arguments. Retain the
separate local, tail and wide checks with the original next function
or its identical replacement. Equality audits are separate from the
production graph. Later sheets at q=34 and 44 use D=8 and 10. At b=1
all widths use the same b=2 sheet, and the local table has only six
entries. The b=2 output uses just one z position.

[ShrinkHigh2752.py](scripts/ShrinkHigh2752.py) accepts the excluded directory and fresh destination. Two default runs yielded the same 21 files, manifest SHA256 `68b032791d89d999288e911c6299e89dd6a5148b5a6bed3fb24990c956233b70`. The two pilot Data modules and generator total 1,752 bytes. The independent check files add 1,105 versus the original checks after isolating B9 from its bundle. Net pilot saving 1,485,395 before shared generator dependencies, excluding the audit. [HighRange.read_range](../../src/ShrinkHighRange2752.lean) reported [propext, Quot.sound] standalone. The 62 integrated reports are pending.

### Closing the B4 consumers

The two default pilots exercise StageBound and Duo.Two respectively.
For the full substitution keep the public declarations in their old
namespaces under new module names. Use the staged sheets as before.
The original K, Wide, Joined, bundle, Bind, Duo and DuoSound proofs
need only their import names redirected, as does the final schedule.
This matters for DuoSound, which reaches Entry via Duo and Bind.
Mixing the old DuoSound with a replacement table would still require
some old data. The two external callers need only the new schedule.

For the entry lists use the very expression that firstBound requires.
At width u=16,32,64 take k=0,1,2 respectively and use
`startsAt k q` for the list. At q=30 only the first two occur. The
old table is the corresponding literal branch of startsAt. Verify
that list identity independently at q=30 and 34 before using it for
44. For each width keep the original comparison of sharing on memoized
output with list entry n, over n≤q and f<2. Applying firstBound yields
the original FirstRow. Neither this inference nor any stage uses
equivalence of candidate algorithms. With those FirstRow and stage
conclusions the unmodified flight proofs give joined, whence
`largeBill (during (scaled bothRate)) * 10^6 ≤ 109` by within109.

[ShrinkHighEntries2752](../../src/ShrinkHighEntries2752.lean) compares the five entry lists at q=30 and q=34. All 167 natural entries matched the corresponding Caps branches byte for byte, 5,361 raw list bytes before replacing the expressions. Five integrated reports pending.

[ShrinkHighRoute2752.py](scripts/ShrinkHighRoute2752.py) takes the excluded directory and a fresh destination. Both 304-file outputs matched with sorted manifest SHA256 `cae1ca82c695ffcad9348162d6235afeb5a176ebf4e4b40e0c2ff075e4a9348d`. All 301 original files matched the pinned inventory hashes. All check bodies matched after removing imports and axiom reports. The three old Entry modules duplicate eight lists from Caps, with 302 entries matching exactly. Replace the two external schedule imports in Uniform2754Remaining and Uniform2752HeavyBillParts together. The new modules preserve the original public names and must be used separately from the original route. The old route segment occupies 19,386,654 bytes including checks. The new segment including 5,652 shared generator bytes and 20 bytes of caller edits occupies 276,140. Net saving 19,110,514 bytes. All 857 integrated reports remain pending.

### C, rebuilding the original leaves

Pilot stores 3 and 9. For each 512-tag word preserve its ordered
53-bit lanes. The observed nonzero entries have top bit 1. Check
this in the encoder. Write one bit for presence. Absence emits zero
without changing any previous field. Presence encodes the offset from
the previous offset. Then write a flag for whether either slope or slot
is nonzero. If both vanish leave their previous predictors unchanged.
Otherwise write both differences and update both predictors. Predictors
start at zero for every word. The offset and slope fields occupy 20
bits each and the slot 12. For a difference d use 2*d if nonnegative
and -2*d-1 otherwise. A two-bit selector chooses a width among
(8,12,15,21), (6,10,13,21), (0,3,7,13) respectively. The largest
width always suffices. Write least significant bits first.

Induct on the number of decoded lanes. The state consists of the exact
unread suffix, the last present offset and the last explicitly coded
slope and slot. Reading a field consumes the selector and its payload.
Even payloads add half, odd ones subtract the rounded-up half, which
cannot exceed the predictor since the original value was natural.
The three branches preserve the stated predictors. Thus the decoder
restores the complete word including zero lanes.

For each 64-prototype word use the monotone drop proof above. Read the
initial bit, then eight groups of six drops with a five-bit width per
group. Returning the unread suffix after each row removes all offset
tables. Induct over rows, shifting the packed tail by 1029 bits.
Materialize each entire leaf with Mathlib eval% as candidate data.
Since both original branch trees and every leaf value are preserved,
the exact prototype and tag functions agree by reflexivity, including
the periodic fallback beyond the last chunk. Compare each function
against the old one in an isolated audit. For deployment preserve
the original namespaces with different module names, so only Store
needs to redirect the ten incoming dependencies.

[ShrinkStoreWords2752.py](scripts/ShrinkStoreWords2752.py) takes the excluded directory, a fresh output directory and optional depth numbers. The two default pilots round-trip 206 tag chunks and 100 prototype chunks. Both runs matched with sorted manifest SHA256 `c6c7fcb612cc200ffb64929636c3ba8025cff126773ad24958697c8442a6f2ee`. Stores 3 and 9 drop from 3,034,967 to 1,724,030 bytes before the 1,328-byte decoder. The decoder typechecked standalone. [ShrinkStoreAudit2752](../../src/ShrinkStoreAudit2752.lean) compares four entire functions. All four reports pending.

Passing depths 1 through 10 twice produced identical trees, manifest SHA256 `aebe18c25ca1cdcfe1fcf106736b2f87eaed8757e031ebb9a473ab31c3bc57cb`. All 741 tag and 393 prototype chunks round-tripped. All originals matched the pinned inventory. The ten modules shrink by 4,763,996 bytes. Charge 1,328 for the decoder, 261 additional directory bytes and 27 for redirecting imports in CompactFullFirst, SupportPages and DetailedFinish. Net saving 4,762,380 bytes. The directory preserves public names, so use it separately from the old directory. The remaining sixteen table comparisons and three root theorem reports are pending.

## Share both early grids after replacing F2

The F2 projection retains the original Early34.grid through 72
slice imports and EndIntervalAggregate. It also includes the same
table in ClosedEarly34. The latter has its own shelf proof.
Early28.grid has one direct importing module, EndIntervalAggregate.
The old Data files only supply the page side of the old grid_shelf
comparisons on these routes. The slices compare the actual lookup
with the late answer independently. Do not drop those comparisons.

Use ClosedEarly34.grid directly and copy the private rows and grid
definition verbatim at 28 into a fresh namespace. For each n prove
`sameGrid : FreshN.grid = EarlyN.grid` by reflexivity in a separate
audit importing the original. Then
`congrArg (Cap.lookup 3 n) sameGrid` proves agreement at every cut,
including out-of-range queries. This uses equality of all entries
and the list shapes, with no claim about estimates at other inputs.
In deployment expose EarlyN.grid as a reducible abbreviation of
FreshN.grid. Redirect GridN imports to OnlyN, preserving their length.
Use disjoint imports for the audit and deployment to avoid a name
collision. Retain FusionRun and EndIntervalBridge in scope. This
saves the two Data files and one entire grid independently of
whether the retained 28 rows can be shortened further.

Both pilots retain identical private declarations and grid expressions. Fresh28 SHA256 `9b6b96fd5152c8a0c5f717c6e4fc77191bdb42e6eb782d57596abc2b8c049d14`. The two Only modules and Fresh28 total 691,445 bytes against 5,792,831, saving 5,101,386 on the F2 projection. Replace all 74 direct imports. Four audit reports pending.

### Deploy the factored 78 ledger

Use a new EndExact78 module suffix with an abbreviation for
ClosedTables.candidate78 and restate its two theorems in RimArithmetic
by direct application. A separate audit imports the old ledger and
proves `ClosedTables.candidate78 = candidate78` by reduction of the
3,160 literal products. Substitution in the checked bound recovers
the original statement with the original lookup. The five direct
callers only need the new import. The audit stays outside deployment.

All 3,160 products matched the original integers independently. The 1,917,126-byte ledger, 628-byte Share2752 module and five 9-byte edits save 755,085 bytes from 2,672,884. The deployment and audit each have two pending theorem reports.

## Reconstruct adaptive support endpoints

For each left list L of histogram pairs, expand every (i,x) in the
first histogram against every ((u,j),y) in the second. Address the
contribution x*y by (ascending u,i+j). Sort the addresses, add
adjacent coefficients at each address and drop zero totals. The
result R has the same weighted sum for any function of the address.
Indeed distributivity gives the expansion, permutation preserves the
sum, and replacing two terms by their sum at a common address
preserves evaluation. Sorting by the lexicographic triple uses no
address bound. In particular there is no carry from the degree to a cut.

Use this algorithm only to supply endpoint lists. For every old left
list, keep the original Certified proof of verifyRoute by kernel
reduction on the supplied list. Keep the comparison with the sorted
job lines and use covered with ready_cert exactly as before. Thus the
proof of Covers is independent of the evaluator. Retain every public
rightN definition because the trim blocks reference individual lists.
In isolated pilot namespaces prove `sameRoutes : Packed.routes =
Support.routes` by reduction and substitute in routes_ok. Check the
individual right lists against the original in the generator too.
The first pilots are 900 and 503. An independent integer reconstruction
matched all 16,904 and 14,552 nonzero endpoints respectively.

The two pilots at 900 and 503 retain all 610 kernel checks. Combined size 231,517 plus the shared 840-byte producer, down 511,737 bytes. The standalone producer also combined swapped cuts and canceled a zero coefficient correctly. Each audit prints order_ok, routes_ok, sameRoutes and original. Each deployment prints order_ok and routes_ok. All reports await the queue.

Two complete runs for 900 503 502 501 513 512 523 500 511 produced byte-identical Lean trees. Manifest SHA256 `965a057446a738714df992a63e03c45fdaa990a8ab55f71c6c69db4a37467a85`. All nine source hashes matched the inventory. The 2,714 lists matched every one of 109,148 endpoints. Redirect AdaptiveSupport imports to AdaptiveCompact with the same numeric suffix and unchanged length. Preserve the job import edits from the scale pass. Net saving 1,731,873 from 2,666,787 bytes including the shared 840 bytes. Fourteen additional reports pending.

## Retain only the vector and digit functions used by the compact route

In the projection with the width replacements, the Matrix path enters
through Vector in Compact. DigitTest enters through CompactEq, the
width slices and the mask tests. Of 28 modules in the original reverse
closure after retiring the Run family, six form the candidate segment.
None of the other 22 uses the three Batch operations, slab9, lit,
lits, peak9, ceiling9, price9, sum6, lite, row9, M17S1 or payload17.
The width files have no such references either. In particular the
M17S1 example certifies a single concrete payload. Discarding that
example keeps coherentOfCheck and every actual coherence requirement.

Retain row6 and six over Joined, and coherentCheck over Select.
Export the definitions from a fresh namespace so the audit can
import the old functions separately. Prove for every s G j that
Slim.row6 s G j = row6 s G j by unfolding. For six use induction
on j. The base is zero on both sides. At j+1 both sides shift the
previous result by 6*s and add the same row by the preceding equality.
This proves agreement without any range hypothesis. Finally
Slim.coherentCheck C = coherentCheck C by reflexivity for all C,
so the same coherence implication follows by substitution.
Deploy through SixRow and DigitCore, preserving both import lengths.

The four deployment files total 994 bytes. The six old modules total 3,999,883 bytes, net saving 3,998,889. Joined and Select both already reach the vector kernel. The isolated audit prints slimRowEq, slimSixEq, slimDigitEq and slimCoherent. All four reports are pending.

## Compact triangular rows by encoding the nonzero bits of each field

For one layout let o(i) be eight times the i-th byte of offsets.
The width of column i is o(i+1)−o(i). Traverse 13 columns of
each of (n+1)(n+2)/2 rows in order. Read that many bits of the
original stream as v. A zero field uses a single zero bit. For
positive v write v = 2^t (2a+1), with t the number of trailing
zeros. Store one bit, t and the bit length b of a in eight bits each,
then a in b bits. Check t,b < 256. All codes are little endian.

For any unprocessed suffix z, taking the low bit identifies the
case. In the positive case the next two bytes recover t,b and
the next b bits recover a, including b=0. Shifting past this
prefix returns z. Induction on the remaining number of fields
proves that the decoder returns v + 2^width times the decoded
tail at each step, since v fits this width. Zero width is legal
and consumes a zero code. Check monotone offsets starting at zero
and no original bits above the final field. Telescoping the widths
then yields the exact original stream.

In Lean materialize only the stream numeral using this decoder.
Keep offsets, End.expand and every blob branch including the default
unchanged. In a separate namespace compare whole blob functions by
reflexivity, hence the original matrices by substitution. Pilot
Rows5 and Rows4 before the other four.

Both pilots reproduced all 260 layout streams before generation. The 533-byte decoder and two modules occupy 1,269,473 bytes, saving 627,464. The standalone decoder returned 513 for the two bytes 1 and 2. Both sameBlob and sameMatrix pairs await the queue.

All 358 streams in 5 4 3 2 1 0 reproduced twice, exact source hashes and identical output trees. Manifest SHA256 `83866d7b90f4f6e74611d74c08727f2e9ff8443a0eeceb15eddd9f6491517451`. Replace the six imports in ChainCompactRows by ChainCompactBitsN. Net 859,659 saved from 2,423,672 including the decoder. The other four files contain definitions only.

## Build stripe records from rank atoms

For each pattern p and degree n, map c then f over 0 through n.
Use zero for c+f>n. Otherwise compute
`readRanks (quickRanks p) c f (2^width n)`. Concatenating rows
of length n+1 puts the entry at c*(n+1)+f. By eval_eq this is the
value required by test and by quickRanks_eq it agrees with fastRanks.
As before, use the producer only for numeral data. Keep the proof
of Good for every individual record by sound and decide +kernel.

More generally, let B and C be any Books, including the original
and rebuilt stripe. The bridge
`getK B p c f i = getK C p c f i` follows by transitivity through
kernel using getK_eq twice. This covers every query, including
the fallback for patterns absent from a book. For the pilots
also compare literal records in isolated namespaces. Independently
compute all entries over the 315 basis terms, including zero padding.
Pilots 1 and 4 matched the original 96 records each.

The two pilots total 44,480 bytes plus 648 shared, saving 790,801 of 835,929. All original Good checks remain. The generator verifies all 16 source bases have 315 terms each. Reports pending for book_agree and both sameRecords proofs.

All 572 records reproduced from the atoms twice. The generated trees were identical and all inputs matched the inventory. Manifest SHA256 `70e23eb56bc0ba8cdd804e54e0a88dadea9a263a74c6da0468c49b3bd5330e85` for 1 4 0 5 3 2. In ReducedStripeBook change all six imports from ReducedStripeN to ReducedPackedN. Preserve the atom dependency edits from the exact bank pass. Total 132,420 plus 648 shared in place of 2,077,756, saving 1,944,688 bytes. The other four files only define records with Good proofs.

## Eliminate stripe partial sum literals

For a fixed column and cuts C let q(i,m) be chunk C i m.
Compute the short section answers once as integer literals with eval%
and keep their kernel comparisons. For the initial 48 jobs use the
first section equality. Given the prefix equality q(0,i) = a and
the next section q(i,m) = b, glue i m gives q(0,i+m) = a+b.
Let Lean infer the type of this proof term. The next use of glue
sees i+m definitionally as the next offset. The conclusion retains
the sum expression instead of duplicating a large integer on every
line. Require the final total to agree with the old literal by
conversion in finish or the final early equality. No section
comparison alone determines an externally required total.

If h : x = y over integers, define rhs h to return y via the
implicit parameter. The saved steps may use rhs StripeLateNcJ in
place of the literal because each public theorem still states exactly
the old literal. The same proof save_eq therefore checks for every
step, including transposed cuts. The two pilots are Early0 and Late1.

Pilots Early0 and Late1 agree at all 88 prefix comparisons using integer arithmetic. The original public statements are unchanged. The modules occupy 25,140 bytes in place of 137,491. All 32 theorem reports pending.

All 252 section answers, 232 prefix sums and 28 step literals were read in order. Every prefix matched the sum of sections and all step values matched the named late theorems. Full tree twice identical, manifest SHA256 `84cdff85725cdf383c83a1f059930173894dffe930f3115bc193d2684a03464b` in order Early0 Late1 Late0 Late2 Late3 Saved. Change Stripe to Totals in the LateN, Saved and Early0 imports only, including internal imports. Probes retain their old dependencies for isolation. All six save 255,670 of 324,593 bytes. Eighty further reports pending.

## Alias29 cost vectors

Compress the input vectors only. Keep the noncomputable checker
and all lev, root and fee statements and proofs unchanged.
Use x and y for the most recent and preceding prices, initially
both S = 2^64. For the next price v define d = (v + y) − 2x
in integers. Encode 2d if d is nonnegative and −2d−1 otherwise.
Store each group of eight encoded values at their maximum bit
length, preceded by that length as a seven-bit field. Check the
length is below 128. The last group may be short.

The remainder modulo 128 recovers the width. Taking the low w
bits then shifting right by w recovers each encoded value, even
for w=0. At even code e recover v as 2x+e/2−y. At odd e use
2x−(e/2+1)−y. Neither natural subtraction truncates a valid value
since the expression is v≥0 and y≥0. Update (x,y) to (v,x).
Induction on the remaining length proves list equality, which
also preserves full and every level check. Use eval% for the
reconstructed list only. Check the whole vector lists independently
in the two largest modules, 3 and 7.

All 14,308 prices matched in the two pilots. The standalone decoder returned [11,10,10,12] on a short signed example. The two deployments and shared 505 bytes save 144,647 of 321,228 bytes. The two isolated audits compare every original vector. All 78 theorem reports are pending.

Two identical runs for 3 7 1 2 0 6 5 4 recovered all 34,945 prices and matched the source inventory. Manifest SHA256 `2ed4642925f643b67ebaef7b96c5899d818964571be60e03508a5ccd03af1f2a`. Redirect the eight numbered Alias29Cost module names to Alias29Diff. All public names remain. Net 358,014 saved from 785,942 including 505 shared bytes. The remaining 53 theorem reports are pending.

## Gather cells at the index boundary

GatherIndex0 through GatherIndex5 consume only packetXYZ and
packetXYZ_ok, once per pair (e,l) with e+l≤6 at each of six
parameter choices. There are 168 such pairs with multiplicity.
The original split pool files and their two forwarding modules
are all internal to this boundary. Preserve one row module for
each of the 42 shelf choices.

For given u b e l materialize a tuple of four triples from
PairLite.get at tags 0,1,2. Order the triples by (false,false),
(false,true), (true,false), (true,true). Select by i then o
and feed the three fields to trio. Case analysis on i,o leaves
the original agrees comparison on each branch. Use decide +kernel
to check it for the actual data produced. The pilot bridge
compares each new packet with its old one for every tag, since
trio returns the third field for all tags beyond 1. Keep each
public packetXYZ_ok statement. No assumption about tags beyond
2 in get is needed. Pilot shelves 50 and 40.

Shelves 50 and 40 cost 3,186 bytes plus 549 shared vs 77,984 bytes before. All 14 public theorems retain their original statements. The two separate audits include 14 function comparisons by cases. All 28 reports pending.

All 46 original modules matched inventory hashes. Two runs for keys 00 through 56 in shelf order produced identical trees, manifest SHA256 `5c5dd30778f80da1587c9fe3e13b30a8d49fa4a0391a97b579a1664d15b59d14`. Rename GatherPool to GatherQuad in the 42 GatherIndex imports. The split front and back modules are no longer needed. The 42 new row modules cost 41,454 bytes plus 549 shared, saving 548,589 of 590,592 including tracked rows. All 168 public packet statements matched the old headers. 154 additional reports pending.

## Rebuild small planes from the checked quantities

For the four indices use the same tuple4 as checkedSlot. Let q
be quickDiff b id x y z w. If q=0 the code is zero. Otherwise
let a,b',c,d be evaluateList for center false, center true,
free false, free true at the tuple. Pack these four numbers in
18-bit fields starting at bit 0. The sign bit at 72 is one for
negative q, with |q| starting at 73. Dense.agrees requires these
four fields and this signed value. For a 96-bit code satisfying
agrees, extracting the successive low fields shows the code is
uniquely this number. Indeed for q nonzero the magnitude is
positive and the sign is determined. For q zero, agrees demands
the entire code be zero.

Store the code at 96*(z*L+w), z and w below L. The ranges are
disjoint by uniqueness of quotient and remainder at L. The
original data literals have no bits beyond the plane. Regenerate
the data for each original x,y branch and keep the zero default.
The chain's checkedPlane and replay proofs remain independent
kernel checks. Pilot planes 4 and 5 with whole-function equality
and substitution in the old checkedPlane theorem. The new producer
depends on ChainBinsLookup, which reaches SmallBase but no SmallPlane.
Do not use this producer as an input to SmallBase.

The two pilots retain 168 branches. Verified original bit lengths and absence of nonzero codes with zero magnitude. Total 8,325 bytes including 783 shared in place of 369,871. Four reports pending for samePlane and trialPlane at 4 and 5.

For the four additional planes the replay check caught the initial width guess at 1–3 before committing those modules. They use 8. The generator now verifies every width against its replay. All six input hashes match inventory and both final runs give identical trees. Manifest SHA256 `285c403f38052c22807160546c5b75d7b553690d5912251e33158974ecb4d876` for 4 5 0 1 2 3. The 402 branches and producer save 737,920 of 756,967 bytes. Redirect the six numbered SmallPlane imports to SmallBuilt in both SmallReplay and ChainBinsPlane. The last four probes are definitions only.

## Regenerate the small series by the least admissible row price

For a given q-table of order n retain the terminal word at (16,11).
For b descending from 10, compute u=16 only at b≥5, and all three
widths 16,32,64 at b<5. The successor uses 16 exactly when b+1≥5.
For each k≤n let N=n−k, p=num u b, d=den u b. Set x to the value
of word N on raw (hist low u b) (denominator u b) (get successor) k.
For each w≤N write

    A(w) = limb R0 ((1+4*R0)^w * ((d+p*R0)^(N-w) * x)) N * 100^w
    D(w) = d^(N-w) * 111^w.

The last inequality of check says A(w) ≤ D(w)*T. Since d>0 at
all three widths, the least such integer T for all w is the maximum
of ceilDiv A(w) D(w). Indeed each ceiling is sufficient by ceil_bound
and necessary because a smaller integer has product less than A(w).
The other checks are independent of T. Pack the maxima in 256-bit
fields at indices k. This is a data producer only. Keep all four
pass proofs and verified, including the original field size checks.
An independent integer calculation found exactly the old words at
every one of the 21 nonterminal positions of orders 28 and 27.
Use function equality in both pilots to cover the default branches.

The two pilots occupy 9,098 bytes including the 556-byte shared producer, saving 72,584 bytes. The independent integer implementation starts from each terminal word and uses its own reconstructed successors. Twelve theorem reports pending for the two sameWord, eight pass checks and two verified statements.

All orders 28 down to 1 regenerated twice from their 28 terminal words. All 588 reconstructed words matched, the source hashes matched the inventory and output trees were identical. Manifest SHA256 `9fe483e64967844692c3ec32159723235a1fdbaba57dfcf6b12954875b401b45`. Redirect numbered SmallQ imports to SmallV. Net saving 532,732 of 629,323 bytes after 556 shared bytes. Additional 130 reports pending.

## Fixed width words with a two-bit tag

Use the same data-only decoder for the outside tables and small
base. Take width w=174 for pathRadix, 49 for price slots and
192 for small base. Every input is a nonnegative integer. Split
into consecutive w-bit fields, starting with the least significant.
Tag 0 means zero, 1 means 2^48 and 2 repeats the previous field
(initially zero). Use tag 3 for a literal. In width 49 store
49 bits. At larger widths store its bit length in a byte followed
by exactly that many bits. All actual widths fit the byte.
Use the original literal if the expression would be longer.

For zero fields remaining the original residual word is zero.
For the induction step, the low two bits recover the case.
In the literal case, removing the tag and any length byte exposes
exactly the original field as the low b bits. A shift recovers
the suffix. In every case pass the recovered field as previous
to the induction hypothesis. The result is the low field plus
the tail shifted by w, equal to the original by division with
remainder. Reuse a named numeral for repeated long expressions.
The representation applies equally to fields with no semantic
interpretation. In particular the same 49-bit split is safe for
a row used at some other width, since the entire integer agrees.

Pilot InteriorPacked and OverlapUnits. In separate namespaces compare
the whole packedLookup and row functions by reduction and retain
the kernel proofs on all public conclusions. For SmallBase the
same argument preserves data, hence low at all indices.

Both pilots round-tripped all 599 branch literals. The standalone decoder passed a repeated scale and literal example. Size 197,529 including 522 shared bytes, saving 399,546 from 597,075. Thirteen reports pending for the six original theorems and seven whole-function comparisons.

Two runs in order InteriorPacked OverlapUnits OverlapLeft OverlapRight ExceptionTable DepleteWholeTable FutureTable DepleteTable InteriorWidth Base yielded identical trees. Manifest SHA256 `153542ef798cfa7439da95ab211dec74405064363c73f80887d8744eda5574a2`. All 1,179 literals and ten input hashes matched. Change OutsideTriple to OutsideStored for these nine suffixes, including internal imports. Change SmallBase to SmallSeed including in ShrinkSmallSeries2752. Net 719,814 saved of 1,062,069 after 522 shared bytes. The remaining 40 theorem reports and same_data are pending.

## Assign histogram bins on first occurrence

At each rank take quickProfile of testRank at the given mask.
Pack the six fields in order left, mid, right, each stay then
follow, in 20-bit slots. Traverse ranks starting with an empty
list of distinct packed rows. Assign the index of the first equal
row when present. Otherwise append the packed row and assign its
old list length. Store each index in 11 bits, its count by adding
one shifted by 11 times the index, and rows in 120-bit slots.
Prefix invariant after j ranks: distinct rows in order of first
occurrence, j assigned indices selecting those rows, and those
indices counted with multiplicity. The new row case preserves
all earlier indices since it only appends. The existing case does
not change any row. Updating the selected count proves the count
claim by induction. There are at most 2,025 ranks and hence all
indices and counts fit 11 bits.

Use the result as candidate data only. Keep the original size
literal, the kernel slices checking every field and index,
and the frequency proof by spectrum. Together these still prove
Bucket.Good even without assuming a bound on computed profile
fields. Check independently that every stored row is distinct,
first occurrences yield consecutive indices, indices and counts
repack exactly, and no high bits remain. Pilot U64B1N2At8 and
U16B8N1At14, including equality of whole Bucket values in separate
namespaces. This algorithm does not reorder the public catalogue.

The two pilots repacked all ten stored bucket encodings after checking first occurrence and distinctness. The 1,054-byte shared producer and two modules total 17,681 of 81,403 bytes. Audits check reconstructed bucket equality, and deployment retains all the fastRank and spectrum checks. 238 reports pending including audit copies.

The 38 private histogram modules in descending inventory order produced identical trees twice. Manifest SHA256 `b3283d99d3bf228eec59c2dec78eaf2a2f215b2d2d1876cb8271b98322e20be3`. All inputs matched their hashes. All 176 bucket layouts had distinct rows, consecutive first occurrences and exact count, index and row reconstructions. Change ChainRimHist to ChainRimBins only on these 38 module names. Net 607,141 saved of 909,103 bytes including the shared 1,054 bytes. Additional 1,952 reports pending.

## Fuse the six reduced guard inputs and pages

Generate Data from sorted at the cut and generate Pages by mapping
page over the 35 degrees. Retain sortedNN, the five disjoint
seven-degree check proofs, and the original Certified constructor.
If d<35 then the row is page data d by map and range indexing.
Each component is a sum over one sign of the weights, with term
|weight| times (a+b*2^464)^d. Zero weights contribute nothing.
For a direct check of stored data decode a by shifting 29 bits,
b by shifting 16 and masking 13 bits, the sign at bit 15 and
the magnitude in the lowest 15 bits. This corresponds to the
original map. Both pilot lists reproduced all 140 component
integers at cuts 00 and 01.

For an isolated comparison the regenerated data equal the old
data by equality through sorted. The lists of pages have identical
length and equal entries by substitution in page at each d. Check
whole-list equality by reduction as well. EndReducedGuard is the
only direct caller outside the twelve inputs and can import the
six fused modules without changing declaration names.

Cuts 00 and 01 shrink from 340,687 to 2,757 bytes, preserving the reverse 10 check as well. The independent signed summation consumed 4,483 terms. All 21 reports pending including two isolated data and pages comparisons.

Two runs for 00 01 02 11 12 22 matched all twelve source hashes and generated identical trees. Manifest SHA256 `776b5d29d7831467df797a642284783f03b6760d441bc0cb0e2f903e2bf6d2f5`. The 9,099 original terms reproduced all 420 page components. Redirect PagesNN to SheetNN in EndReducedGuard. The combined saving is 963,638 of 971,909 bytes. Thirty additional reports pending.

## Combined route projection through 6c16af5cc

Run ShrinkExcluded2752.py with the full width tree as above. After the
earlier width estimate, expand the F2 imports, use the pinned replacement
sources and apply redirects throughout the closure, including new
callers. Measure edits by the byte length difference of module names,
then check that the resulting source graph admits a topological order.
This projection retains the earlier assumptions on deployment names
for profiles, banks, values and width. It excludes test and audit roots.
It has no bearing on whether the Lean declarations elaborate or how
long they take to check.

Two complete runs produced identical files. There are 9,560 reachable
modules, 498 removed and 501 added relative to the width stage, and
933 subsequent changed import edges. The four legacy scale bank imports
were already dealt with at the previous stage. Of the 66,981,221
projected bytes, 3,184,699 remain private across 83 modules. The saving
since the width stage is 42,988,011 bytes. The remaining gap to 32 MiB
is 33,426,789 bytes. Even omitting every remaining private byte would
leave 30,242,090 bytes to cut. The top ten remaining source sizes
include several replacement modules as well as the original tracked
tables, so work on both kinds is needed.

SHA256 for the new output files follows.

    69a8fa1aadea5f08b41e947e50be4da665df1f178a8987e4e7969aded30963fe  redirects.tsv
    e24f09b7bdb315e767d8811095cab649226a65df245bae9cc7493db5b73bf7f4  remaining.tsv
    87f04ef0bb1207b9b27e1a58c930be2c6dbd6365f474856f0fdf7bcc8b263210  sizes.tsv

## Reuse the width proof for both order-six checkpoints

For the two private columns at stages 3 and 6 decode the 18
208-bit digits per word. For every (x,y,z,k) either all three
digits are nonzero or all three vanish. Both tables give the
same bit mask, 1,211 occupied groups over 480 columns. Use
MaskColumns.offers with precisely this mask and each old base,
feeding the first new edge into the second restart. A fitsSlice
check over 0 through 8 implies the original test by slice_of_fits.
Hence lookupEq gives equality of the first edge with its base.
The original first edge equals that same base by its old check.
Substitute their equality into restart to get equality of the
second bases. Apply lookupEq at both second checkpoints and
compose the equalities. This proves equality for all rates including
the fallback, without weakening the domain to cached entries.
The two new modules include checked, so they also replace the
small Half and Check wrappers.

Replace Q6Half and Q6Check imports in Seven by Q6S3 and Q6S6 and Q6M6 in Q6Prefix by Q6S6. On the width projection the mask helpers are already present. The two files use 2,090 bytes and caller edits remove five more, saving 358,585 of 360,670. Six reports pending including the two equality proofs. SHA256 for the two outputs in order is `2140749b0b100343ab0fb42a171f917dceee7a8e92f646601a5f5c293cf51fa5` and `5b1445d594aa8b61b1bbfeb8ef90a354c6a7e7d02dcbfb59dfc7ca59fa6a8ad7`.

## Exact rolling ledger encoding

A 53-bit significand does not suffice for every entry. Both tuned
tables include entries with 98 significant bits after removing
all factors of two. For x>0 factor x as m times 2^t with m odd.
Use the zero pair for zero. Encode t in eight bits and a flag in
one bit, then m in 53 bits for short mode or 98 bits in long mode.
Check both bounds explicitly for each cell. To avoid any issue
with the exponent for a pure power of two, check t<256 as well.

Decode by reducing modulo 256, reading bit eight, then masking m
after shifting right nine bits. Restore x by shifting m left t.
The encoder's upper bound on m ensures shifting past the field
returns exactly the remaining word. By induction, recording the
row length separately preserves all leading and trailing zeroes
and hence lookup at every index. Keep certified and coverAll with
all original conclusions. The two book pilots compare four entire
ledgers. The third module applies the same method to archive.

The two pilots round-tripped all 7,599 ledger entries. The standalone decoder returned [6,40] for a 53-bit and 98-bit example. Both books total 117,282 bytes plus 365 shared, saving 157,081. Eight reports pending across the two pairs of price theorems and four ledger comparisons.

Both runs in order Book SparseBook Archive gave identical output and matched the input hashes. Manifest SHA256 `6890b91a4aae2f6605bac16ee3af6e53d084e210b3f857e3ee014d439b4f1298`. All 10,759 integers reproduced. Rename Rolling to Encoded in imports for these three modules, including both imports in the archive. Net saving 276,289 of 444,946 bytes. Four additional reports pending for same_archive, twoCovered, threeCovered and noLoss.

The same store induction applies at depth zero. Passing 0 to ShrinkStoreWords2752.py reproduced both tag chunks and ten prototype chunks twice. Manifest SHA256 `a1f00f0b6a83b20690521f08e71568a8985926eaf7d160f37e6f125ea0c282d0`. Rename CompactStoreRoot to CompactStoreSeed in StoreWords2752, DetailedMeanMatch and DetailedMatch. The decoder is already shared. Net 61,402 saved from 162,175. Three pending audit reports compare tags, prototypes and the entire root store.

## Recover the interval output and endpoint ledgers

For n=28,34 and c=0 through 5, take the first n+1−c entries of
candidate78 row c. Divide each numerator by
(1020·32400²)^(78−n) in the naturals, then embed it into the
integers. This recovers the old output exactly when multiplication
back by that power yields the old numerator. Both sizes passed
the multiplication check at every entry, 159 and 195 respectively.
Keep the original compare checks, agreements and final deployment
theorems and compare both out functions in isolation.

For the separate endpoint ledgers the guess that every endpoint
is the reduced fraction u/2^128 for u in sparseReceipt is false.
At (1,0) the stored endpoint is 272861/3071728980000000, whereas
u=30227206737625072013703454645 and

    u * 3071728980000000 − 272861 * 2^128 = 722406153904384.

This difference is positive and below the denominator, so the
original outward test holds. Preserve that exact fraction.
For the other 3,159 positions put g=gcd(u,2^128), then use u/g
and 2^128/g. Both divisions are exact and the pair is coprime,
including 0/1 at u=0. All those positions matched the original
numerator and denominator lists. Pilot both entire ledgers.
The End module already imports the sparse book, so the new direct
dependency on it adds no module to the closure.

Redirect EndData to EndSeed and EndIntervalOutput to EndIntervalResult including F2 callers. EndSeed uses the same sparse book as End. Saving 246,026 of 250,558 bytes. SHA256 in that order `0886873de856ac6321f589be22f865d8cf5aa2523fd4a86302048390471f5b23` and `4ccedb5c774b00bc6a20caf1aa884c7bb38988de992093b4d537f2a7f68761c2`. Four equality reports and nine existing interval theorem reports pending.

## High words from the stages

For a two-argument rate table g and last index q, put N=3(q+1).
Start at zero and fold right over indices 0 through N−1, sending
(i,r) to g (i%3) (i/3) + (r <<< 208). After processing the suffix
starting at j the result is the sum over i≥j, i<N of the corresponding
rate times 2^(208(i−j)). This follows by shifting the suffix sum one
place and adding the new constant coefficient. Thus if the coefficients
fit, reading position 3k+f at f<3 and k≤q returns exactly g f k.
For the actual caches avoid any assumption about fit by comparing
the entire natural number with the literal, including unused bits.
The existing kernel checks of the reads remain in force.

Generate only candidate numerals with eval%. In order use the terminal
function g11, then g10 or stage10, then stage9 down to stage2, then
the three stageU functions, each using the preceding cached table as
before. For q=73 the first two belong to Kernel, the rest to Run.
For q=50 all belong to MediumRun. Pilot the two q=73 Kernel words.
The isolated bridge for each group has type
`[Trial.z11, Trial.z10] = [z11, z10]` with the corresponding list
of names for other groups, by rfl. Since the definitions consume
only prior words, replacing earlier groups by definitionally equal
words preserves every later stage. No comparison module belongs to
the deployment graph.

Pilot Kernel → Direct saves 22,700 bytes including the common fold. SHA256 `cc27fabea81052fea8ba6735eb4b93742bcebac8bb7864c72c95c73c79b9df82` for Direct, `ddfb30a12f0dfa85f76671aa8cd1db37739148569c29ad52552430ef050c7c19` for the fold. CompareKernel checks both complete words.

Redirect Run → Gen and MediumRun → MediumGen. Savings 125,818 and 102,058 bytes, with SHA256 `e4b1e07dea26deb26eae71079dd501576b0f89996cec7cb257abdd019166ab78` and `6b2791068c89a7fae8601d9d8fd7b8bbdb84d9190cddd10de381f8d4dea162ba`. Comparison claims cover eleven and thirteen words respectively.

## MiniLate via finite rows

At target N use B = 2^(64*N+32). Compute a table for each height
4, 12, 28, 60, 124, 252, 508 in order. Its entry (n,j) for
0 ≤ n ≤ N, 0 ≤ j ≤ 93 equals dx at arguments B,n,4*j.
The height-four table is fixed n everywhere since code zero never
selects draws or split. For subsequent heights fold over n in ascending
order. Use body unchanged, supplying the previous row for draws and
the complete preceding height for split.

Induct first on height, then on the number of completed rows.
At k=0 the value is fixed n. For positive k in this grid, draws
at n=0 returns zero without a previous row. Otherwise every draw
reads index k−h truncated at zero from row n−1. All heights are
multiples of four, so this index stays on the grid. In split, each
read is at n−i and k−i*h with the same truncation, including the
unchanged pair at i=0. The height induction hypothesis applies to
every such pair. All other branches ignore the tables. Appending
the row therefore establishes the next invariant. The final entry
(N,93) gives pay B N.

Pilot N=28 and N=27 against the stored integers before the full set.
Generate expected numerals only. Preserve all 29 original bill checks,
including the independent bound on pay 1. The comparison statement
is `(List.range 29).map Trial.expected = (List.range 29).map expected`
by rfl, and both defaults are zero.

All 29 entries match in independent integer tabulation, including the largest 52,124-bit value. Redirect MiniLate → MiniGrid. SHA256 `3865d60b7f38ae04ef4c7db945890a78b33c23a4a170d294e5a3255888c97c92`. Saving 126,336 bytes including the individual axiom commands.

## Pair law and search share one table

At b=2,3,4 the two source lists have lengths 41,61,91 respectively.
Direct integer comparison gives Search = 0 :: 0 :: Pair.drop 2
in all three cases. In Pair both initial rows are the constant
2^20 in each of the 80 slots, since at least one list is empty.
Preserve this distinction even though the positive lengths agree.

Generate Pair using the exact same start, next and digs as tabs.
Beginning with start, take one next before producing the first list
because the b=1 list is empty. For each subsequent b use the square
of the current state both for the digs input and for the next state.
For row t use n=(t+1)/2 and m=t/2 and the rows expression
w = (d[n] / Y^m % Y) n! m! mod B^80, C=2^(bt).
After i steps of scan the remaining word is floor(w/B^i) and the
accumulator is the sum of its first i original base-B digits.
This follows by Euclidean division at the next step. At that step
append the ceiling of 2^20 times the updated sum divided by C.
These are cumulative counts of a subset of the C equiprobable
assignments by the pair law, so each ceiling fits 21 bits. Equivalently
the original successful scan supplies an upper bound by a 21-bit
digit. Recheck tab_ok unchanged and compare both groups of three
lists by rfl, since scan alone permits nonminimal upper bounds.

Independent pilots at t=15,16 for each b, and also t=0..14, agreed
by splitting the residues in halves. For x,y choices of left-half
list sizes multiply the convolution of the two smaller count laws
by choose(n,x) choose(m,y), then sum. At one residue the count is
concentrated at nm. Truncating after index 79 preserves every lower
coefficient since degrees are nonnegative.

Redirect PortPairTab → PortPairNew and SearchCost → SearchRows. Including PairRows the modules use 17,211 bytes, saving 176,323 bytes. SHA256 for PairRows `2c388c4bfe2d42dfddf60a6ddc641b4e5d6e46e8cc07dda63578e0d361f4f335`, PortPairNew `f3cf80e64516e0eb15a0ede3a27b85a7e722f5540e428c7a846c720b587c7b0b`, SearchRows `180c1e6c9889da4690b28ed4737389087ef7b3c53b8b61e1f07e4f46a3211b6d`. Queue checks both whole-list identities as well as the original two theorems.

## Projection through b2cc1eb15

The two-root projection now has 9,561 modules, 997 changed imports
and 65,485,684 bytes. This is 31,931,252 over 2^25. The 69 remaining
private modules are only 1,380,208 bytes. Even deleting those entirely
would leave 30,551,044 to cut. This counts proposed redirects and
the full generated width set. It is a source calculation conditional
on successful integration and kernel checks.

SHA256 for redirects.tsv, remaining.tsv and sizes.tsv in that order

    00965a1378a073bb1b3b546c6c686af38b734116f205499ea005c60bd96e373a
    5ee65c4467c8d18e988030cb52dde6540591a4703db33ddb3d435874d85faec0
    dafc8d2b7b85a60aa4b167878b9498381ee80f11ba2cfcc7a37e30d76a78b891

## Four later curves and two guards

For any list L of integers of length n, if for all i<n the value
L[i]?.getD 0 equals f i, then L = (List.range n).map f.
Lengths agree and each in-range index on the right reads f i
since the range starts at zero. The left default never fires.
Use the exact functions in u_checked, v_checked, w_checked and
side_checked, expanding fast and second and the guard lookups.
Lengths in this order are 79,78,77,78 by inspection of the lists.
Pilot the first pair. Import the underlying functions directly
so no later curve depends on its own verification theorem.

Apply the same identity at lengths 77 and 78 for the guards, using
the signed power sums in twoGuard_checked and sideGuard_checked.
Keep the weight histograms and both original tests. Each replacement
pair has a separate bridge comparing both complete lists by rfl.

OneData → OneMade pilot saves 77,003 bytes. SHA256 `bc64b2b8720b5cf4f2bcceb018a30ef633da42362574702d744d692ba347d862`. The added inputs already occur in OneStep and One.

ScaleStage → ScaleBuilt saves 76,688 bytes and ScaleTwo → ScaleDuo saves 37,120 including all eight guard reports. SHA256 `5519f562b6d63d3b075af17ef6118a98838219a7f3debfe0af0ba9ef98d587f1` and `3cf385a2ada5bbc8353efd3eaa7653bf0b04146c1abb08458aa7f81b172884f2`. Redirect the ScaleTwo import in ScaleBuilt as well.

## Radius fee and U vectors

For c<6 take row c of candidate78. At stage j the value at i is
the signed j-th difference with shift operator E−256, using zero
extension. This holds at j=0 by the definition of the row, and
ChainRim.step proves the induction step. Thus ChainRim.nums c j
is the nonnegative part at index zero. Use this function for the
23−c entries of row c. Python iteration on rows zero and one and
then the remaining four agrees on all 123 indices, including 35
implicit zeros. None of the 88 explicit entries lies outside the
triangle. Two nested list lookups with zero defaults therefore
preserve the entire fee function. For the bridge compare all six
finite rows to the original by kernel reduction. The original
feesComputed check stays intact. Keep first and den unchanged.

For U4, U6 and U5 apply the earlier eight-entry second-difference
encoding to owners as well as every v list. Its initial two terms
are both 2^64 independent of the actual first entry. The subtraction
in the decoder is safe by the identity 2x+d=y+v at each step.
Pilot U4 and U6 before U5, checking all the reconstructed lists.

JointBase22 → JointRows22 saves 71,105 bytes with SHA256 `9d989aadf6f8e7d5c3ae589841abeee11121aa2b9eabe9d0b7165a0914252b47`. The bridge compares all 138 positions of the enclosing rectangle, including 15 outside the triangle.

Redirect U4, U6 and U5 to V4, V6 and V5. All 9,134 entries round-trip. Net saving 96,511 bytes with the shared decoder already charged. SHA256 in this order `90f99fd743f99f6f4da6155ecbf1538fee72958c921182b5f07b9d7ad530d0fb`, `c77d19b7331b69c15069656c20dd4848b2e915f0fd442e3ab9778d225109b7c3`, `cb7f73f3edf318bb7dac28dcdcd26860b1fe009276612aec80998d95b5d7315e`.

## Four bank records and detailed prices

The earlier stripe argument uses only frontPattern, the degree and
the checked rank formula, all unchanged for each rBank record. Apply
the identical rankRows expression to Bank0 and Bank1 first, then to
Bank2 and Bank3. Compare each new record list to the old by rfl and
retain every Good witness.

For each of the 84 words per detailed table, digit zero vanishes
and no digit above q is used. For each digit x at positions 1 to q
write t for its trailing zero count and b for the bit length after
removing those zeros, with both zero at x=0. Both fit eight bits
because the slot width is 160. Store t, b, then the b bits of x
shifted down by t, consecutively starting at the low end.
Read the two bytes, take the next b bits and shift left by t.
The residue modulo 2^b excludes all subsequent digits. Removing
16+b bits leaves exactly the encoding of the remaining digits.
Induction on q then recovers the original word by adding the
rest shifted by 160 at each step and shifting once more for digit
zero. Keep the default zero branch. Compare both sets of 84 words
and retain the three width tests and direct theorem for each.

Bank0 through Bank3 → Rank0 through Rank3. All 288 records match independently. Saving 71,461 bytes after charging the shared code once to the earlier stripes. Output SHA256 in index order

    850b665cefa968c6592619170c778495ffb530125c05a0aba5a0df85b8515e2c
    318fa24d0700303341ccf0fa875242e61b7f08a1e19b36e064e4999f6ac898bd
    6b799cc6473962ba82c10884f502287bfea2768dc0d5c5128b9fa2c3c2bd3632
    365a43c65c44c842b70e16254eb76f4721af83b111f3c11d6ad5b4c5d759cfdc

Mean → Odds and Data → Bits. All 168 packed words round-trip. Net saving 41,012 bytes after the shared reader. SHA256 `72bf668269d21574faebdec0558994f8fd64248c9857f1b1320b71f92c9a7053` and `40cf027bd62dba35ec358d8149bd96aeffa561a24afab9623e6bc8f302b43b10`.
