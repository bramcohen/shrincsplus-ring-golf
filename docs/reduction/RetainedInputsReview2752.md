# Retained inputs at 33de913e3

This review follows AssumedInputs2752 at c242bb0e57. PASS concerns
the paper implication with its cited mathematical estimates and the
finite checks specified below. It does not assert a Lean build.
I wrote RetainedH1, RetainedContact, RetainedRows and FinalDate.
H1 below is a self-review and fresh arithmetic replay. Independent
review of the contact argument is separate. The direct and terminal
sections do not use my older RetainedTerminal estimate.

| Input | Verdict | Scope |
|---|---|---|
| H1 | PASS | Self-review using the cited schedule lemmas and the four arithmetic checks below |
| Z, direct | PASS | GroupedPair with reachable keys, grid-500 source and staged candidate78 |
| W1 | PASS | Small suppliers and source cuts |
| W3, terminal | PASS on paper | Refined Walk, conditional on the stated source identifications and 69 upper numerators |
| W4 | PASS | Common source and threshold alignment |
| Cap sum | PASS | Separate width ceilings |
| hM1 | PASS | Balance implication with retain, joint and late inputs |

The longer second direct replay and high-load Walk regeneration are
reported separately below. The W3 verdict does not certify those
unfinished computations.

## H1

I used the four statements of LargeRetained.heavy_of_retained.
With q=i+1, counting helper **indices** keeps the product measure
even for duplicate ticket values. The block union counts a fresh
index once by the single central interval property. A compulsory
entry uses one of those indices. An immediate non-arrival uses none.
Thus the four physical filters give exactly the count ceilings
(29,15,12,14) and (33,18,12,14). The resolution test is unused.

In each block telescope the four differences of center counts.
With C entering, m arriving and h surviving, exits equal C+m−h.
Block zero has no arrival. In later tested blocks C+m is at most
29 or 32 respectively. After the width-16 allowance the maximum
over the first nine blocks fits the last endpoint in each schedule.
Keep that maximum fixed through the history comparison. The first
bracket includes zero. At subsequent endpoints subtract the lower
contraction at the previous limit from the upper contraction at the
new limit, **both at the new prices**. This is valid because exact
masks give a nonnegative kernel before rounding. Subtracting different
tariffs, or removing an upper spill estimate from an unrestricted
upper bound, would lose the implication.

### sweepRetained — PASS

Use RetainedH1 §2 and RetainedRows §2. The last paragraph of
RetainedContact §10 points to a nine-endpoint calculation in
RetainedH1 §2. That reference is stale. The installed argument uses
1,2,3,5,8,13,20,29 directly. Omitting endpoint 4 throughout is valid
since the contact estimate for 5 covers every exit count in (3,5].

The ordinary cover dominates on each regular retained draw. In the
matching argument a prescribed excess uses the last label record
and fixes its successor. Basic choices can relax the exclusion count
after this separation. The nine-turn displacement bands are disjoint
modulo 2049, so the eliminated ordinary root only sends excess to
later roots. The guard allows both exit lags 9 and 10 from block 8.
The sweep arrival factor may omit the exclusion deduction. Keep the
common target word until exact masks have been counted. Descending
subset inversion then counts histories, which permits upward and
downward rounding of the positive backward actions. Include S(30,16)
once before multiplying by W.

I replayed retained_h1.py. All 78 ceilings agree. For (16,48) and
(32,47) every forward bracket lies between its directed endpoints.
The lower margins in ticks are 0.020396959509 and 0.030838409013.

### firstRetained and middleRetained — PASS on arithmetic

Here the separate contact argument is needed to price the two branches
on the common retained event. In particular the split between a freed
slot and a compulsory arrival has to precede the rank contraction.
With those estimates, start with flag zero. If X is the ordinary action
and Y a single change, the two accumulators update by
(V,Z) ↦ (VX, ZX + VY). This pays a normal term or a single modification
and cannot introduce a second modification. Use S(34,19) once for the
early dates. The middle consumer already accounts for the exceptional
event outside the retained sum.

I ran Uniform2754WorkerThreeDeepFull.py --full and compared successive
differences to all six lists in LargeOriginalCaps. All 51 pairs agree.
At (32,29) the two improvements round down to 1518252 and 29459.
Subtracting these floors from the original ceiling sums 390492639
and 9286386 gives 388974387 and 9256927. Only the latter consumer
then adds 21242 to give 9278169. Both arithmetic comparisons pass.
The contact and history premises are under separate review.

### finalDate — PASS on the corrected route

Use FinalDate, independently of the older HighTerminal compression.
The event here is unrestricted. The weight already includes the unit
cap. Keep the center count in the joint census through both lane
evaluations. A lost unit can appear in at most two compatible profiles,
so pay twice the prefix error with the sorted upper profile (q,3,1).
Taking separate maxima over the center count for the two continuations
works by positivity and avoids assuming an ordering in that count.

For dates 36–39 take the eight ordered degrees 3 through 10 and the
residual. For 40–43 use the full region comparison before rounding
the tail of degrees at least 11 together. Only the sum is used.
I ran deep_final_tables.py and the cell loop in FinalDate. It checks
the nine ceiling sum against row 3(j−36)+k, column q−29, for every
cell. The four date-37 totals in the order (32,39), (16,40), (32,40),
(32,41) are 2589, 770, 1051, 417. The eight date totals are

    39501586 20972593 11118340 8579399 16184995 8411261 5758921 4434841

Their sum is 114961936. The rounded budget has no slack. A surplus
in another cell could not repair a pointwise failure.

## Direct

### Z and the source comparison

For load q use accountRate with i.val=q−1. Its first two entries
vanish. At each larger load expand entry at positive root count ℓ.
The seven calls in OffsetAction.sweep start at book zero. Its
root charge is read at shift 500 from the two rows of TraceLight.
The next two free selections of sizes n and e leave F=q−ℓ−n,
then F−e. Multiplying out the width-dependent factors gives

    choose(q,ℓ) choose(q−ℓ,n) choose(F,e) u^(n+e) (u−1)^(F−e) / u^q.

Thus the postponed factor can be taken outside each state sum.
At e=F its exponent is zero. The two lanes each use 232 bits after
alignment, so returning to 32 bits costs a divisor of 2^432 after
the root and weight denominators. At steps 3–6 free coefficients
increase under 31/30,481/480,1,1. For nonnegative continuations
this preserves domination. A flag at full output is suppressed by
lanes, including when its continuation would be outside the domain.

For each lane, expand the three forms at multiplicities K−n,n−t,t
then invert supersets on each coefficient. With denominator
R(16R)^K 4096^n the two numerators are the positive parts of phase
zero and half the difference of phases two and zero, with the latter
zero at j=K. Applying the coarser ceiling to a grid-500 ceiling is
exact since 32+8n≤232. The masks stay separate through this step.
Use finalLane at book 8, with both scans restricted to n<26.

For the old positions, deleting a bonus a in the selected prefix
replaces it by b≥1 and 1+az ≤ a(1+bz) coefficientwise. Outside
the prefix it changes nothing. Iterate this before aggregating
weighted subsets. The two marked groups have ordinary and marked
rates 2 and 4. Choosing the marked subset first gives precisely
the two binomial factors in each group. Keep the assignment
divisor 2048^p in the fee and the falling factorial outside it.

The empty rear stays separate. It is non-isolated with cardinality
zero, so no nonempty mask can share its lastKey. Its unit polynomial
forces s=0 and gives p! times the front coefficient at scale 2^(53p).
For a nonempty rear, bound each admissible coefficient by its class
maximum before summing. The empty and nonempty mass sums are disjoint.
This also handles a maximum of whole responses. In the fine regime
retain the sum over individual masks.

For q≥13 the isolated query indices are 0 through 5, 10 and 11.
At a pooled query each has first key component 1. Isolated indices
6 through 9 instead have first component at least 8. A non-isolated
query can only use count zero. No eligible omitted index can therefore
increase the queried supremum. At low q the unpooled minimum with q
must retain 6 through 9 when reachable. This is why a blanket deletion
of those four rows would be invalid.

### Direct price inputs — PASS

I used the staged Uniform2754RimArithmeticEndExact78.lean, Git blob
b70f5166be52b8a97c75109e0f1f33208cf4e432. This is an ISO_EXTRA input.
At 33de913e3 it is absent from public src. The following check uses
the unsaturated table. Take the list literal after the declaration
of candidate78 and before candidate78Checked. The row lengths run
from 79 down to 1. For each c<6 start with its first 29−c entries.
At index i read max(0,first entry), then replace each adjacent pair
(a,b) by b−256a. The initial prefix retains every entry needed
for those reads, by induction on i using ChainRimBridge.step.
I compared all 159 reads directly to terminal_inputs() in
Uniform2754WorkerThreeRetainSat2752.py. All agree, including zeros.
For each read x I checked

    x·2^74 ≤ (1020·32400²)^79 · 256^i · t(c,i)

with t computed by the upward division in GroupedPair. This verifies
the required inequality without a general priceEq assumption.
The pulse row for c≥6 has only the constant coefficient.

### Integer checks — PASS

GroupedPair --counts reproduced 1462773 entering states and 236871
columns. For each of the 26 positive-load outputs I compared the
numerator N and the corresponding entry t of pairTicks by

    (t−1)·2^512 < 10^6·N ≤ t·2^512.

The ceilings total 1016573717. GroupedPairCheck --last tested
134160 outputs and 1372800 comparisons. The maximizing index zero
is common to the last-book sums for these data.

I ran RetainReachPrice with its pairTicks read from GroupedPair §1.
This changes the input path because Uniform2752RetainAssembly.lean
is absent at 33de913e3. I reused the terminal_inputs table checked
above. All 26 strict inequalities at shift 560 pass. The smallest
margin occurs at q=22, about 0.0694308777 millionths of a µG. The
sum before row ceilings is about 1016.573701570284 µG. The 48 extra
bits apply to exactly one fee per summand. They cancel in the final
division and require the correspondingly wider digits. The unrestricted
rear maximum would introduce rows excluded by lastKey. Its sum is
irrelevant to this pointwise comparison.

The unpacked GroupedPairCheck replay is in progress. I have compared
its lines through q=19. The primary grouped calculation and the finer
reachable calculation above both ran through q=28.

## Terminal

### W1 and W3

Use the WalkBill replacement, including RefinedGate at both ordinary
and terminal admissions. In tag 3, erasure makes the badge list start
with 4,2 when both positions exist. Trimming the second badge using
the original tag gives 4,1. The age-two term therefore permits the
early contribution of 4v. Each spare uses N for either entrant.
Using the earlier PairUnit prices would change the calculation.

The first two measured loads vanish. I checked the three small caps
against paidThree, paidFourOnce and paidFive. They already bound
measured at indices 2,3,4 by 350957700, 54626071, 976935797 in
billionths. For 6 through 19 unfold settingsAt at index q−1 and use
joined_eq_sum. For 20 through 28 I compared all 27 threshold pairs
in RetainSourceDefs with SixPrefix.settings by exact arithmetic.
Use joined_large and flightUpper on measured with these cuts.
Retain the entire sum before applying the three width bounds.

The late setup tests have two distinct parts. For each of six input
states, evaluating the age product at one gives the sum of its
nonnegative coefficients. The strict test against 2^1024 therefore
justifies extraction. Scatter by the number selected at age two
and its marked bit. The omitted marked binomial is one since the
incoming mark count is at most one. Summing both permitted output
flags gives Packet.bound, excluding the true flag at full output.
The dictionary indexed by output total, first age, remaining second
age and their tags accumulates exactly the dot test for totals at
most 9. Absent keys give zero. The 2^500 increment belongs inside
the test. These are the two clauses of StreamSparse.guard. Separately,
the strict 2^192 check on kept plus old for each marked state gives
the digit condition for Stored. State six is consumed without another
encoding. Do not merge the two ceilings for old debt and spill.

### Replay scope

I ran the WalkBill conversion on all 69 supplied numerators.
WalkExact checked both orders on 96 exact stage prices for q=6…9
and the separate tariff samples for q=13,20,28. In WalkBill --all
I have regenerated q=6…20 across all three widths. The independent
regeneration at q=21…28 is still running. The comparison for that
range uses the paper's supplied upper numerators pending this check.

### W4 and cap sum

Keep the physical source of retain_natural, namely sharedRaw.expand
through Temperature.joint and the natural deck at gridUnit. Exchange
only finite sums on the direct side. On the terminal side each of
the eight stages uses the same thresholds for a fixed load and
width. Distributing a nonnegative transition over accumulated starts
equals summing each start's contribution separately by linearity.
After the last rank the same price functional acts on that sum.
Use the width ceiling on this whole expression. It need not bound a
sum of eight rounded prices.

The 69 width ceilings sum to 113464697411. The three small suppliers
add 1382519568. I checked every refinedTicks row and the total
114847216979. The smaller sum 113464697387 rounds across widths
and is unused. Replace the row predicates, caps and sums together
in RetainJointPort. Its original 1023.28 conclusion cannot be carried
over to these prices.

## hM1

The two amounts add to 1131.420933979 before fees, leaving
4.579066021 below F=1136. Apply retain_natural with the one
123/1000 fee outside F. With L=1144 and the Bands assumption
2^20 · totalCost exactRows ≤ 2530580843, multiplying the balance
by 2^20 gives 4921334123 ≤ 4940365824 with 19031701 ticks left.
Use images2752_low_bill_of_bands. The ledger scale is 5713/4002.
The fee and 9199/1000 adjustment already occur in m1_le_10375_balance.
The Bands premise cannot by itself be routed through the smaller
4271/2 fold allowance. The separate joint bound of 2233210306 ticks
does fit that allowance of 2239234048 ticks. Neither route needs the
older 1023.28 wrapper.
