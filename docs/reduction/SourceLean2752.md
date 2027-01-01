# Source certificates at 2,752 bytes

Design against main `1b346f719`. Follow [SourceReview](SourceReview2752.md)
and [WalkReceiptCorrection](WalkReceiptCorrection2752.md). The table
separates structural reductions from the actual numerical obligations.
Time estimates are planning ranges for new kernel work with imports
available, not build results.

| Module | Input already in source | Result | Estimated kernel time |
|---|---|---|---|
| SourceTopLoss2752 | Top2752LostBound.plan_lost_bound and SignLogCapTail2752.capPlan_model | A4 at capPlan for every key | under 2 s |
| SourceWalkGrid2752 | RetainWidthSplit.glue, WalkGuardGrid, refinedSum and three small-load bounds | W3 from 69 width ceilings | 2–30 s |
| SourceTicketSupport2752 | RimTickets, RimCook and RimStack | triangular support of the actual MenuDP operators | 1–10 s |
| SourceTicketLinear2752 | same | additivity and scalar transport through cook | 2–20 s |
| SourceWalkArithmetic2752 | exact integer products | dyadic upper rounding, addition, product and division checks | 1–10 s |

A4 needs no additional collision hypothesis. Use the existing
plan theorem with narrowPair and the model equality. In particular
there is no need to re-evaluate the HT3 match tables.

## W3 and W1

Use widths directly, avoiding the six extra ticks per receipt. At
q=6…19 choose settingsAt t and rewrite joined_eq_sum. At q=20…28 take
cuts20 through cuts28 from RetainSourceDefs, rewrite Sources.joined_large
and apply entire to flightUpper with check_grid and ready_grid.
The same S serves all three widths. Apply glue with widthTicks and
ticks. At q≤2 measured is zero. At 3,4,5 use paidThree, paidFourOnce
and paidFive. Sum by measuredBound and refinedSum. The resulting exact
bound is 114847216979/10^9 ≤ 117578906/10^6. Equivalently the stronger
integer fastScore bounds can use RetainWidthProof.width_bound.

For W1 keep six separate Stored facts for the prescribed prefixes
of finalStage_ungrouped_p. In the natural recurrence use the original
age for incomingWord and young only on transition. At b=0 the first
step forces the outgoing bit true and the second step has zero reserve.
For b=1…6 propagate accumulated row masses by
M(b+1)=M(b)A(b)+α(b)P(b−1)B(b), M(1)=0. Distributivity gives the
six start contributions with the correct suffix products. Finish by
the dot with End and add α(7)P(6)Direct. The common denominator is
2^192 L₁. For the existing packed evaluator targetRoom is just
Nat.div_mul_le_self. This last comparison cannot certify the starts,
transitions or terminal entries.

Check nonnegative upper values m·2^e by splitting a signed exponent
into e⁺ and e⁻. A/B ≤ m·2^e iff A·2^e⁻ ≤ B·m·2^e⁺ for B>0.
Use cross multiplication after adding fractions over the product of
denominators or multiplying their numerators and denominators. An
upward integer rescale to grid d is (n+d−1)/d, d>0. Its product
with d covers n by Euclidean division. This also proves the nested
ceiling identity by comparing both sides with an arbitrary integer
upper bound. This approach keeps powers factored until the final
comparison. Test a single load and width before projecting full cost.

## Z

The target is CommonPairRows in Uniform2752RetainAssembly, exactly
26 rows. commonPairRow uses the actual shelf and catalogue. The
support invariant here is for MenuDP.cook itself, since the existing
WarmChain.supported applies to a different evaluator. At n+1 every
predecessor of an out-of-range index has j>n or s>n even after a
decrement. Thus push preserves support. chargeN, finite sums and
iteration preserve it pointwise. Induct on fuel with h,k generalized
for cook. The stop and exhausted branches return the supported suffix.
Draw sums charged pushes of children. Split sums powers on the suffix
or on a child. This proves the installed case at fuel 521 without
unrolling 521 calls. For linearity the same induction uses distribution
of each of the four products and commutation of sums. At height zero
use the actual k=0 test first, and for k>0 a split returns x since
k≤c·0 fails. Never truncate an arbitrary unsupported suffix.

For the 159 moment values, share successive signed differences on
the first 29−c cells for c=0…5. Induct on rounds using the two adjacent
indices in RimBridge.step. Taking positive parts only on emission
costs 2,036 differences rather than 18,815. Use the 74-bit upward
scale on the actual candidate78 values. The histograms and moment
table modules omitted from git must be supplied by the queue. Source
hashes and floating-point replay alone cannot discharge a Lean bound.

Neither the 26 full direct evaluations nor the 69 width evaluations
has a defensible kernel-time estimate before measuring the first
certificate of each kind. Avoid reducing the full nested rational
sums with decide. The row evaluator comparisons and the certificate
checks remain distinct work even when the final budgets are closed.

[SourceTopLoss2752](../../src/SourceTopLoss2752.lean) specializes the proved plan loss bound to capPlan.

[SourceWalkGrid2752](../../src/SourceWalkGrid2752.lean) proves W3 conditional on WidthRows at the installed cuts.

[SourceTicketSupport2752](../../src/SourceTicketSupport2752.lean) proves support for arbitrary cook fuel and both installed front and rear rows.

[SourceTicketLinear2752](../../src/SourceTicketLinear2752.lean) transports sums and natural scalar multiples through cook, including degree-dependent pushes.

[SourceWalkArithmetic2752](../../src/SourceWalkArithmetic2752.lean) checks dyadic sum, product and rescaling by integer comparisons.

## Moment rows without padding assumptions

Implement the shrinking row as trim n x. At positive n emit read x 1
minus 256 times read x 0, then recur with n−1 and x.tail. The identity
read x.tail j = read x (j+1) follows by cases, including an empty list.
By induction each j<n reads exactly the jth signed difference. To emit
n+1 prices output the positive head and then the n prices of trim n x.
The strengthened induction compares x to the first n+1 entries of
power b y for arbitrary b. After trimming, the comparison holds at
power (b+1) y by step. Index i of the resulting list therefore equals
the positive head at power (b+i) y. Start at b=0 and the actual lookup.
Scale coefficient i by up (2^74 · entry) (denominator i). This proves
both coverage and minimality of every scaled price, with no assumption
about a digest or the length of the original ledger. The six ranges
contain 159 entries. Their total difference count is 2,036. A first
kernel check of the shared arithmetic should take seconds rather than
requiring a search over all paths. The generic proof does not evaluate
the entire ledger.

[SourceMoments2752](../../src/SourceMoments2752.lean) derives the exact scaled moment ceilings from the shared signed recurrence.

## Exact forward recurrence with the first unit throughout

A rescaled UPPER does not directly bound fastScore, which incurs
intermediate ceilings. Use the linear functional on natural kernels
instead. Write U(b) = populationUnit gridUnit i q b, H = U(1)>0,
a(1)=1 and a(b+1)=a(b) advanceUnit(u,b,q,1). By populationUnit_step,
induction gives H=a(b)U(b) for 1≤b≤7. In particular all multipliers
are nonzero. For a natural continuation F let B(1,F)=0 and set

    B(b+1,F) = B(b,ordinaryStep u b q F) + a(b) ingress(grid,i,q,e,t,b,F).

For b=1…6 use startStep_eq. Dividing the second summand by H cancels
a(b) and gives exactly startStep. Thus B(b,F)/H satisfies ForwardBound
with equality. For the terminal continuation T put

    Z = a(7) numerator(grid,gridUnit,i,q,e,t,0) + B(7,T).

Indeed divisor at p=0 is U(7) by reduction. The charge plus the final
table entry is Z/H. Apply Terminal.width_forward and Source2752.widthCost
to obtain the sufficient natural comparison

    widthTotal t i Z · 10^9 ≤ widthTicks q i · (widthDen · H).

This is the same scale as WalkBill, independent of intermediate
rounding and needing only the natural functional at one continuation.
For an upper witness m·2^e split the comparison at that number using
monotonicity of natural multiplication. This separates the 69 cheap
budget checks from the expensive Z bounds. The functional uses ingress
on the already encoded young rows, preserving the original incoming
digits. It can subsequently be evaluated by a sparse population
induction without changing this target.

[SourceWalkExact2752](../../src/SourceWalkExact2752.lean) proves ForwardBound and the exact combined mass identity at the first population unit.

[SourceWalkReceipt2752](../../src/SourceWalkReceipt2752.lean) reduces WidthRows to 69 bounds on exact natural totals and their integer budgets, proving positivity for all loads.

### Telescoping to equality and eliminating the budget table

To recover equality keep the exact step identity above. At suffix n
of the walk put T(n) = B(7−n, suffix(n))/H and c(p) = charge at p.
Then c(n+1)+T(n+1)=T(n) for 0≤n<6 by identifying stageTotal at
b=7−(n+1). Induct on n to get

    sum(p=0…n) c(p) + T(n) = c(0) + T(0).

At n=6 the pending term vanishes by B(1,F)=0. Apply piece_last
and piece_eq to the width sum, factor the two prices and 10^6,
then substitute the exact combined mass identity. This yields
widthCost = widthTotal(t,i,Z)/(widthDen·H) for every threshold
function, including the installed cuts.

Define M = floor(widthTicks · widthDen · H /
(10^9 · widthAtom · pooled)) using natural division. By div_mul_le_self
the budget holds identically for M, even at a zero multiplier.
It suffices to compare Z ≤ M with no table of proposed answers.
Similarly for the direct price put N = floor(pairTicks · 2^512 / 10^6).
Then N/2^512 ≤ pairCap by the same argument. Comparing the common
direct row with N/2^512 and Z with M feeds retainOfCommon at once.
These are sufficient checks and the floors introduce no assumption
that a denominator divides the allowance.

[SourceWalkEquality2752](../../src/SourceWalkEquality2752.lean) telescopes the fixed-denominator recurrence to equality for the actual widthCost.

[SourceTargets2752](../../src/SourceTargets2752.lean) eliminates conversion premises and deduces the retain bound from just the direct and Walk numerator comparisons.

### Identification with the existing sparse evaluator

[RetainCommonWidth2752](../../src/RetainCommonWidth2752.lean) already
provides an exact sparse score and the sufficient bound exactWidth.
Use its cached evaluator directly. The extra conclusions here are
equality of the rational price with that sparse score in first units
and a single floor taken after scaling. For q≤28, induct on b≤7 with
arbitrary continuation. At b=0 and b=1 the sparse lists are empty.
At b+1 for 1≤b≤6, Sweep.exactStep identifies the continuation and
ingress terms of mass. Products.multiplier agrees with factor by
induction since stageUnit reduces to advanceUnit at unit one.
Thus exactMass agrees with mass on all continuations. Substituting
in Terminal.exactScore_eq identifies the two natural totals, and
width_eq gives the exact price. The older exactTarget floors before
multiplying by a(7), so it cannot exceed firstLimit. The direction
needed here is to use the full firstLimit with exactScore.

[SourceWalkSparse2752](../../src/SourceWalkSparse2752.lean) identifies widthCost exactly with the cached sparse score in first population units.

## Removing common content in the exact Walk rows

The common denominator makes coefficients large, but entries sharing
a transition row often share a large factor. At a bundled row a with
vector V compute g = gcd(V(0),…,V(a.n)), using 0 as initial value.
For each e≤a.n, g divides V(e) by induction on the number of entries.
Thus g·(V(e)/g)=V(e), including g=0 when all entries vanish. For any
price vector P, induct on the dot length to get

    g · dot(P,V/g,a.n+1) = dot(P,V,a.n+1).

Keep the original path when fitsVec already allows a single emission.
Otherwise emit cachedVec on V/g, then scale its batch by g. By scale_eq,
cachedVec_eq and vectorValue this gives exactly the old dot, including
the pointwise fallback. Apply bundle_eq to get equality of each merged
observation on any input batch. Equality of output lists is unnecessary.
Induct on b≤7 with arbitrary continuation F. The successor uses radix_eq,
the merged observation equality, merged_scaled and the induction at
ordinaryStep F. The initial term is unchanged. Hence the resulting
commonScore can replace Terminal.exactScore without a slack term.

[SourceRowContent2752.py](scripts/SourceRowContent2752.py) counts calls
to the row emitter before and after factoring, for the exact first-unit
recurrence. Width 16, q=6 uses 17,199 versus 10,050 calls and q=9 uses
103,704 versus 57,038. These are Python row counts, not kernel times.
The gcd and final scaling have their own cost, and large-load resource
usage remains unmeasured. To reproduce, pass the load as the argument.

SHA-256 of the two stdout lines in load order, including final LF,
is `c5acede6d8480f99dbf317df8d1c1f1687cbd7ba8bd61289cb21c21f9551d81d`.

[SourceRowContent2752](../../src/SourceRowContent2752.lean) implements scaled emissions and proves divisibility and the dot identity, including all-zero rows.

[SourceContentProof2752](../../src/SourceContentProof2752.lean) equates the content-reduced score with the exact natural total by induction on continuation observations.

## Relational induction for rear tickets

For any relation on Tickets closed under finite sums and common
chargeN, assume each pair of same-index operators preserves the
relation. Then cook with the same recipe preserves it between the two
operator families. Induct on fuel for arbitrary h,k, with the two
suffixes fixed. In the draw case apply induction, then the operator,
charge and sum. In the split case apply the operators repeatedly
to the suffix or lower child and again charge and sum. All returns
of the suffix are immediate. Inducting on the list gives iLayer.

For rear take R(x,y) to mean x=y and x(0,s,j)=0 for all s,j.
Each lateI can be paired with an operator using rateTicket at n=1
everywhere. At degree zero both outputs vanish. At degree one the
inputs vanish. Higher degrees see the same rate by definition,
and both empty supports return zero. Thus any suffix with zero
constant slice sees only the ordinary rates. For a triangular x
let c=x(0,0,0) and let tail(x) zero out the degree-zero slice.
Then x=chargeN c oneTicket + tail(x) by support. The additivity
of iLayer follows by list induction from PreservesAdd.cooked, so
its value on x is exactly c times the full fresh value on oneTicket
plus the ordinary evaluation on tail(x). This includes c=0 and
the empty list. There is no need to commute a fresh push past
an ordinary one.

[SourceTicketRelation2752](../../src/SourceTicketRelation2752.lean) transports a relation closed under sums and charge through many, cook and iLayer, and proves iLayer additivity.

[SourceTicketFresh2752](../../src/SourceTicketFresh2752.lean) proves the rear fresh and ordinary decomposition for arbitrary triangular suffixes, including empty supports and layers.

### Cauchy products without a polynomial quotient

Keep the three full coefficient indices until the last read. Define

    (x ⋆ z)(n,s,j) = ∑ i≤n ∑ a≤s ∑ b≤j x(i,a,b) z(n−i,s−a,j−b).

There is no finiteness premise on x or z, since each read uses finite
ranges. In the first argument ⋆ preserves sums and chargeN and sends
oneTicket to z. Let X,S,Y denote one-place shifts of the respective
index with zero boundary. Each shift commutes with right multiplication
by z. At index zero every affected term vanishes. At a successor peel
the zero term with sum_range_succ' on the affected range and subtract
successor from successor on the shifted tail. Hence the constant push

    X (a x + b Y x + S (c x + d Y x))

commutes with right multiplication too. Apply Compatible.cooked or
Compatible.layer with P(x,y) meaning x ⋆ z = y, including the zero
operator for empty supports. Starting at (oneTicket,z) therefore
factors each early layer using its single unit evaluation. For rear
apply this to the steady term of Fresh.rear. This proves the full
coefficient identities. At n≤D only factors of degree ≤D are read.
For triangular factors only a,b≤i and s−a,j−b≤n−i can contribute.
At s=0 the a sum has a single term, giving the front formula.
Thus this stronger representation implies the proposed truncated
identities without silently dropping unsupported coefficients.

[SourceTicketProduct2752](../../src/SourceTicketProduct2752.lean) proves the full coefficient product commutes with X, S and Y shifts and every constant push.

[SourceTicketFactors2752](../../src/SourceTicketFactors2752.lean) factors constant recipes and front layers, and proves the fresh plus ordinary product formula for rear layers.

### Single-slot reconstruction of installed tables

Define a slot multiplier as iLayer on a singleton list with suffix
oneTicket. The front fold starts with oneTicket and replaces a suffix
z by the slot multiplier ⋆ z. The rear fold starts with oneTicket
and replaces z by z(0,0,0) times the fresh slot plus the ordinary
slot ⋆ tailPart(z). In each induction on the list, use front or rear
on the singleton with suffix equal to the original remaining layer.
Unfolding iLayer twice gives exactly the desired cons. Triangular.layer
supplies the suffix premise for rear. This proves equality of every
entry for either fold. For initialFees apply cook_factor also at the
outer stamps call and leave the far anchor and precision outside.
For finalRows retain the original isolated-mask branch, using a fresh
singleton at the h-dependent due, and otherwise take the rear fold
at the q-dependent due. Thus no warm programme, reordering of slots
or off-by-one convention on a root is needed in the reconstruction.

[SourceTicketFold2752](../../src/SourceTicketFold2752.lean) reconstructs stackFees, initialFees and finalRows from single-slot tables, including the isolated-mask case.

### Pay the assignment divisor exactly once

In commonPairRowP the group already divides by 2048^p. The replay
grid instead stores a fee *after* division. To install a replay
integer in Prices, use g=64+5s+2p+8y and for a fee bound N/2^D set

    U = feeGrid N (D+11p) g,       price = (U/2^g) · 2048^p.

Dividing both sides of N/2^D ≤ price by 2048^p gives precisely
le_feeGrid, since 2048^p=2^(11p). Using U/2^g directly would already
fail at N=1, D=0, p=1, s=y=0. Here the fee is 1 and the latter
price is 1/2048. For coarse nonempty and fine use feeNum with
D=84q+11s. For coarse empty use feeUnitNum and D=42q. In the
nonempty bound fix s first and supply zMax at that s to fee_le_num.
There is no maximum over s. For fine use the actual lateClass and
limitOf in zClass. Replace each occurrence of initialRows by the
sum of first at the two installed roots and each finalRows by last.
The tables agree by first_eq and last_eq, even under the filters
and maxima. Multiply these three fee bounds by the nonnegative
falling factorial and thermalGrid, and sum as in intPrices_valid.
This gives a Prices.Valid instance, hence a direct upper bound by
commonPairRow_le_P. The remaining comparison uses the grouped
numerator and all its source transitions.

[SourceFeeTables2752](../../src/SourceFeeTables2752.lean) reconstructs the four actual coarse and fine ticket maxima from single-slot folds.

[SourceFeeGrid2752](../../src/SourceFeeGrid2752.lean) proves the three rounded ticket bounds at the grouped shift while preserving the outer assignment divisor.

[SourceFeePrices2752](../../src/SourceFeePrices2752.lean) proves Prices.Valid for rounded folded fees and bounds the installed commonPairRow by their price functional.

### Exact integer contraction before polynomial packing

For a feasible term set h=j+b, a=K−j, L=q−K−b−p. Require j≤K,
c≤h, l≤L, K+b+p≤q and s≤a. The three lengths in thermalGrid_closed
are then A=h−c, B=a−s+l, C=L−l. Their sum n=q−c−p−s.
At c≥6 put T(c,0)=2^74 and T(c,i)=0 for i>0. Otherwise use tGrid.
Then gridPrice(c,i)=T(c,i)256^i/2^74. Define

    R = ∑ u≤A,v≤B,w≤C choose(A,u) choose(B,v) choose(C,w)
        · 8^u · 4^v · 8^(n−u−v−w) · T(c,y+u+v+w).

Here the powers denote ordinary integer exponentiation. The thermal
price is exactly R·256^y/(2^74·8^n). To see this termwise multiply
by 8^n, split n into the selected count r=u+v+w and n−r, and cancel
8^r·256^r against 2048^r. No division by a variable coefficient occurs.

With U the normalized fee integer, the product of the restored
fee and the thermal price, divided by 2048^p, is therefore

    U R · 8^c · 4^(a−s) / 2^(138+3q+2a−p).

Indeed 256^y cancels 8y bits. The remaining exponent is
138+5s+2p+3n, and adding 3c+2(a−s) yields the stated exponent.
It is independent of the terminal choice, fee index and age mix.
Multiplying by upper weights at shifts 32 and 32+8b gives exactly
E=202+8b+2a+3q−p, at most 510 since a+b≤q≤28. This scalar identity
retains y through q, so it requires no unproved vanishing of fees at
indices outside the shorter packed range.

[SourceThermal2752](../../src/SourceThermal2752.lean) evaluates thermalGrid by an exact natural triple binomial sum including the saturated pulse.

[SourceContraction2752](../../src/SourceContraction2752.lean) aligns normalized thermal and fee terms and both lane shifts at denominator 2^512 with the uniform 510 exponent bound.

### From one term to a full mask price

Represent a raw fee table by (s,y) ↦ (N,D) before the normalized
rounding. For fixed q,K,j,b,c,p,l define cellNat as the double sum
over s≤K−j and y≤q of the natural numerator in normalized times
the falling factorial (K−j)↓s. By distributing division through the
two finite sums the price divided by 2048^p is exactly cellNat divided
by 2^cellShift. In pairRearP use the fine table if K<5 and j+b<6.
Otherwise use the empty table for v=∅ and the coarse table for every
other v. Distribute the coarse sum times its shared price and use
add_sum_erase to recover a sum over all masks. Thus for arbitrary
rear weights D(v), even without a sign hypothesis,

    pairRearP / 2048^p = ∑ v D(v) · cellNat(v) / 2^cellShift.

Every c≤j+b satisfies the same exponent. In pairBillP distribute
over j and c, retaining the exact A and D peaks as coefficients.
For the grouped call bounds on r,n,a,b imply K+b+p+l≤q whenever
the incoming marked state has k+i≤q. The cutoff at 26 stays outside
the entire sum, so no upper-bound convention is needed there.

[SourceMaskPrice2752](../../src/SourceMaskPrice2752.lean) sums the integer contraction across fee choices and arbitrary mask weights with the exact empty-mask split.

[SourceGrouped2752](../../src/SourceGrouped2752.lean) rewrites the actual pairGroupedP on feasible states into cell numerators while retaining exact lane peaks and the cutoff.

### Exact dyadic terminal path

An alternative for the pre-grouping terminal evaluator is to keep both
installed lanes at their native 500 bits. This avoids the need to
prove a separate inequality about saturation and grouping of peaks.
In particular no rounding of individual c≥6 terms is introduced.
Take raw numerators by removing the division in lanes and finalLane,
respecting the forbidden true flag at the right endpoint. Compute
the peak by maximum on naturals starting at zero. By induction it
commutes with division by the common positive scale, including when
the two flag numerators are added before maximizing.

At q≤28 and j≤K≤q, cellShift ≤ 138+5·28 = 278.
Multiply cellNat by 2^(278−cellShift). With the two lane numerators
all terms now have one denominator, 2^1278. Sum first over v and c,
multiply by the front peak, then sum over j. This natural bill is
exactly the rational bill times 2^1278. The zero branch stays zero.
The remaining grouped weights are naturals, so pulling out the same
denominator through the four sums gives an exact terminal table.
Substitute its quotient into commonPrefix using commonPrefix_mono
on Sound states. This gives an upper bound on commonPairRow by
transitivity from FoldFees.upper and evaluates the terminal part
without rational arithmetic. It does not yet evaluate the prefix.

[SourceLanePeaks2752](../../src/SourceLanePeaks2752.lean) identifies both installed peak operators with exact natural maxima at their native scale.

[SourceTerminal2752](../../src/SourceTerminal2752.lean) computes the full grouped terminal as a natural at 1278 bits on every feasible marked state.

[SourceDirectRow2752](../../src/SourceDirectRow2752.lean) applies terminalNat_eq through the installed common prefix to upper-bound commonPairRow.

### Prefix with no rounding of intermediate states

A common natural scale also works for the seven prefix steps. Write
the actual commonRate as r/d with d>0. Use 1/1 at b=0, u/(u−1)
at b=1,2, then 31/30, 481/480 and 1/1. This is a finite check
over three widths and eleven stage indices. For a continuation G/U
each integral-rate scan at rate r has numerator

    ∑ i≤n choose(n,i) r^i G(i)

and denominator U. For the free scan at rate r/d multiply each
summand by d^(q−i) and use denominator d^q U. This works because
n=q−size≤q even on an infeasible state. The two dual scans use
only integral rates 4 and 2 and hence preserve the denominator.
In the paired sum, multiply each natural continuation by the
corresponding aTick before adding the flags, retaining the cutoff
n<26. This adds a factor 2^500 to the denominator. Induct on prefix
length with arbitrary state, starting at terminalNat and 2^1278.
The fixed denominator factor at each step is d^q 2^500. A separate
Sound premise is unnecessary because the arbitrary continuation
has already replaced the original terminal on the reachable states.

At the root sum only positive i and multiply by choose(q,i)(u−1)^(q−i).
Sum the four position numerators before division by u^q times the
prefix denominator. For each width use widthConstant and the pooled
coefficient, as for Walk. A shared denominator for all three widths
is widthDen times the product of their three root units. Multiply
each width numerator by the other two units and sum. Cross multiply
against the direct allowance at 512 bits. This supplies a purely
natural reference for every direct comparison, though the unshared
recurrence is too expensive to use directly for full kernel evaluation.

[SourceScans2752](../../src/SourceScans2752.lean) proves the stage-rate table and exact natural dual and free scans with a state-independent denominator.

[SourcePrefix2752](../../src/SourcePrefix2752.lean) gives an exact natural evaluation of commonPrefix for any terminal table at 1278 bits, with positive common scale.

[SourceRoots2752](../../src/SourceRoots2752.lean) expresses the installed direct bound as a sum of three natural width numerators over positive units.

[SourceNatural2752](../../src/SourceNatural2752.lean) reduces the retain bound to 26 direct integer comparisons and 69 compressed Walk score comparisons.

### Sparse direct evaluation shared over all four positions

Transpose the natural prefix into weighted lists of Marked states.
Interpret a batch X by value F X = ∑(s,w)∈X w F(s) with multiplicity.
For branch weights w(i) concatenate scaled children over i≤n, dropping
zero-weight branches. Induction on n and scale_eq give the weighted
sum of their values. Perform the two marked scans, free scan, cutoff,
then the ordinary and flagged successor singletons with their aTick
weights. By the branch identity, valuation of this emission at F
is exactly the one-step natural continuation with F on successors.

Initialize one batch per width and load using positive i with
choose(q,i)(u−1)^(q−i). Advance a batch at stage 7−(p+1) by expanding
each entry with its emission and collecting equal states using radix.
Induct on p with an arbitrary incoming batch. By radix_eq and expand_eq
the final valuation with terminal T is the initial valuation with
prefixNat T p. This does not require an injectivity proof about the
radix code because push still checks equality of states. Use four
five-bit count fields followed by three flag bits for the index.
Finally sum the four terminal values on one shared final batch.
Neither transition nor initial mass depends on d, so none of the
seven transitions need repeating across the four positions.
This removes the recursive enumeration of whole histories, though
ticket and menu evaluation still requires separate sharing.

[SourceScatter2752](../../src/SourceScatter2752.lean) expands one direct scan into weighted successor batches and proves valuation equals the natural continuation.

[SourceBatch2752](../../src/SourceBatch2752.lean) replaces all recursive prefix histories with a single sparse batch per width and load shared across all four positions.

### Pool the three widths after stage two

For k=0,1,2 let U_k=rootUnit(k,q) and w_k=widthAtom(k) pooled(k,q)
times the other two U values. All four position sums now use the
same denominator directDen. Compute the first three sparse moves
at b=0,1,2 for each width separately. Scale the resulting batches
by their w_k, concatenate and radix-collect. Run the last four
moves just once at k=0 on this pooled batch, then sum the four
position values.

Indeed shelf is independent of u at every b≥2, so aTick at those
stages is independent of u. In particular all frontPeak and hence
all terminalNat functions at fixed d agree. For p≤4 induct on p
to compare prefixNat at k and at 0 pointwise on every state. A
successor has b=7−p≥3 where ratio is independent too, so the two
planNat calls and their inputs agree. The valuation of the last
four moves therefore has the same continuation on every input
batch. By radix_eq, append_eq and scale_eq it distributes over
the weighted concatenation. On each of the three parts move_eq
and unfolding just the first three moves recover the original
rootNat. Distribute the finite position sum and rearrange natural
multiplication to obtain directNat. This pools before the largest
batches without moving a width-dependent free rate across the join.

[SourceWidthShare2752](../../src/SourceWidthShare2752.lean) identifies the common terminal and last four prefix stages and proves each root can use them at width index zero.

[SourcePool2752](../../src/SourcePool2752.lean) sums exact sparse populations at the first common-rate stage and obtains retain_pooled from 26 pooled comparisons and 69 Walk scores.

### Share terminal columns before masks and after front peaks

For any batch, evaluating a finite sum of continuations equals summing
the evaluations by distributivity and induction on the list. Thus move
the first-mask sum outside the valuation. Tabulating a range in descending
order by concatenation costs the same as summing its valuations by
append_eq and sum_range_succ. A singleton of zero weight can be omitted.

For a marked state write k=lit, i=one on the base, f=one on the mark,
N=q−k−i. Emit (k,i,f,r) for r≤N with the outer picks weight of
terminalNat. Collect, then emit (k,n,L,l) for n≤r, a≤i with
L=r−n+a, l=i−a, weight choose(r,n) picks(i,i,f,a). Collect again.
Evaluate this column at the sum over b≤L of choose(L,b) times
billNat(k,n,b,L−b,l). Two uses each of radix_eq and expand_eq
followed by the tabulation identity recover terminalNat term for term.
Use 16 and 20 bits for the two keys. Collisions only affect compression
as collection still tests equality. Both batches are independent of d,m.

For a fixed first mask omit n≥26 and emit (K,j,L,l) for j≤K=k+n
with weight frontPeak(k,n,j). Collect. Its continuation sums over b≤L
with b<26 and binomial weight as before, then c≤j+b and v with the
remaining three factors of billNat. For n≥26 both sides vanish. Otherwise
interchange j and b and distribute the peak into the c,v sums, obtaining
the column evaluation even when b≥26 since that term is zero. The last
collection eliminates n before the cell charges. No shape bounds or
numeric inequalities are assumed for these identities.

[SourceColumns2752](../../src/SourceColumns2752.lean) collects mixed counts and binomial columns once per load across first masks.

[SourceFront2752](../../src/SourceFront2752.lean) eliminates the front multiplicity before pricing the rear cells.

### Collapse rear masks and pulse counts

Fix K,j,b,p,l and put h=j+b. For K≥5 or h≥6 split v=∅ from the
sum at each c. Every remaining raw function equals that for {0}
pointwise, independently of d and m. Hence use one empty cell and
one nonempty cell weighted by the sum of nonempty rear peaks. For
smaller K,h retain the full sum. This reduction alone replaces
16 cell evaluations by two in each coarse column.

When 6≤c≤h, priceTick(c,y+u+v+w) is zero unless all four indices
are zero. Apply the singleton sum identity in u,v,w. For y=0 the
remaining coefficient is 2^74 times 8^(h−c+B+C) where B=K−j−s+l
and C=q−K−b−p−l. Multiplying by the cell factor 8^c gives
2^74 times 8^(h+B+C), independent of c, including at c=6.
Thus replace c by min(c,6) inside cellNat alone. Partition the
c range into c<6 and c≥6. The second part is empty or coarse,
so sum the empty peaks and nonempty peaks separately there and
charge just two cells at c=6. Do not replace c in the peak itself.
These identities need no correctness assumption on the raw table.

[SourcePulse2752](../../src/SourcePulse2752.lean) proves pulse saturation at six after restoring the thermal factor.

[SourceRearMasks2752](../../src/SourceRearMasks2752.lean) aggregates rear weights over pulse counts and nonempty coarse masks.

[SourceJointCost2752](../../src/SourceJointCost2752.lean) connects the grouped evaluation to the retained cap via retain_joint, conditional on JointChecks and WalkChecks.

### One integer digit for all thermal shifts and fee indices

For fixed s set A=j+b−c, B=K−j−s+l, C=q−K−b−p−l and
D=q+A+B+C. Define S(n,f)=∑_{i=0}^n f(i) X^i and
H(n,w)=S(n,i↦choose(n,i) w^i 8^(n−i)).
Let U(y) be the integer feeGrid in cellNat at this s,y. Form over ℕ

    P = S(q,U) H(A,8) H(B,4) H(C,1) S(D,i↦priceTick(c,D−i)).

Take coefficient D. For any n≤d, coefficient d in S(n,f)Q
is the sum of f(i) times coefficient d−i in Q by monomial
multiplication. Peel the first four factors from the left.
At every step the remaining degree covers the next range by
construction, even if the input is outside the installed shape.
The last coefficient reads priceTick(c,y+u+v+w). Combine the
three exponents n−i on 8 by range membership. This gives exactly
∑_y U(y) contracted(c,y,A,B,C). The extra room in D avoids
assuming a vanishing lemma for fee entries with y>s+p.

Evaluate H(n,w) at r by (w*r+8)^n using the binomial theorem.
Take radix R=P(1)+1. Every coefficient is below R by nonnegativity,
so RimArithmetic.packed_digit recovers the desired value from
(P(R) / R^D) % R. This handles arbitrary raw inputs without
a fixed-width fit assumption. The outside factors in cellNat
are independent of y and multiply this digit. Evaluation uses
two linear scans per radix and three powers in place of
(q+1)(A+1)(B+1)(C+1) inner products per s.

[SourceThermalSeries2752](../../src/SourceThermalSeries2752.lean) peels the coefficient shifts and evaluates the three thermal lines by ordinary integer powers.

[SourceThermalIndex2752](../../src/SourceThermalIndex2752.lean) proves that a single coefficient reads the full fee-weighted thermal contraction.

[SourceThermalDigit2752](../../src/SourceThermalDigit2752.lean) replaces the four inner sums of cellNat by one carry-free integer digit per s.

### One digit for every s and rear count at once

The four-factor proof works for any larger D. Write a=K−j,
h=j+b, T=q−K−b−p−l and choose D=q+h+a+l+T.
Fix one raw table F, which is independent of c. For a weight
W(c) sum over c≤h and s≤a the panel polynomials from the preceding
argument with A=h−c, B=a−s+l and this common reverse degree D,
scaled by W(c) 8^c (a falling s) 4^(a−s). Since q+A+B+T≤D
in all cases, the coefficient at D of this whole polynomial equals
∑_c W(c) cellNat(F,q,K,j,b,c,p,l) by additivity. For any r its
evaluation factors into

    (4r+8)^l (r+8)^T
    ∑_s (a falling s) 4^(a−s) (4r+8)^(a−s) S(q,U_s)(r)
    ∑_c W(c) 8^c (8r+8)^(h−c) S(D,i↦priceTick(c,D−i))(r).

This follows by splitting the exponent a−s+l and distributing
the product of sums. No bound on l or the raw grid is needed.
Apply the same digit theorem with radix one plus this expression
at r=1. This avoids rebuilding the fee factor at each rear count
and the reverse price factor at each s. For the full rear sum,
swap v and c. In fine mode use one digit per mask. In coarse mode
use the digit for ∅ and one digit for {0} with W(c) the sum of
all nonempty weights at c. The earlier mask identity applies
before taking each weighted sum, so this also agrees with rearSum.
For the synthetic single-panel arithmetic check four Python reference
sums (including q=28, A=9, B=10, T=9) agreed with the isolated Lean
digit calculation, 2.977 seconds including startup and 400654336 bytes
sampled peak. This measurement excludes generating the actual fees.

[SourceWidePanel2752](../../src/SourceWidePanel2752.lean) uses one common reverse degree for the entire weighted rear sum.

[SourceSpanDigit2752](../../src/SourceSpanDigit2752.lean) factors the fee and rear scans and extracts the full weighted cell sum using one division and one remainder.

[SourcePackedCost2752](../../src/SourcePackedCost2752.lean) derives retain_packed with two digits per coarse entry and one per mask in fine mode. The 26 PackedChecks and 69 WalkChecks remain.

### Pool Walk terminal prices across widths

The exact load-six replay RetainExactSix2752.py returned ticks
218599, 13499 and 111 (stdout SHA256
3bed77f3be040756389158417f3cdb1da469efaabc4d42d8b193c352fefde6db).
[SourceWalkUnion2752.py](scripts/SourceWalkUnion2752.py) counts
positive states in width order, then union and intersection
(stdout SHA256 b457dbe3486d2a50f188939d04506370103f19219c4c4dffe75b2c7d8d6fa037).
All three ordinary terminal supports coincide at 4168 states.
Direct starts have 687, 833 and 833 states with union 833.
Pricing the union decreases the count from 14857 to 5001.
The equality below needs no support agreement.

For width i put U_i=populationUnit(gridUnit,i,q,1) and
w_i=widthAtom(i) pooled(i,q) U_j U_k for the other indices j,k.
Keep two separate populations. Scale runContent at seven by w_i.
Scale seventh at prefix six by w_i times the stage-seven multiplier.
In each population concatenate the three lists and collect by full
output state. The price for the ordinary population is lastPrice with
the direct flag false. On the other one apply unseen to lastPrice
with the direct flag true. Both prices are independent of u at stage
seven. In incoming, den=4096 and num=1. In freeAt and calcSum the
only appearance of u is through starts(u,7)=0. The remaining tariff
depends on q alone. Apply radix_eq, append_eq, scale_eq and seventh_eq
to get exactly the sum of w_i times scoreContent for the three widths.

By content_score and width_eq the sum of the width costs is this
natural number divided by widthDen U_0 U_1 U_2. All factors are positive.
Thus one integer comparison per load against ticks(q) times that
denominator, after multiplying the numerator by 10^9, suffices.
Apply splitWidths directly in the same structural bound as source_joined,
then use the same three small loads and refinedSum as source_walk.
This needs just 23 pooled Walk comparisons. It does not imply the
69 separate width bounds.

[SourceWalkUnion2752](../../src/SourceWalkUnion2752.lean) collects three weighted width lists separately for the direct and ordinary stage-seven tariffs.

[SourceUnionBound2752](../../src/SourceUnionBound2752.lean) uses 23 aggregate Walk comparisons and the 26 packed direct comparisons for retain_union. All numerical comparisons remain open.

## Cost gate for the 95 separate comparisons

The separate target is DirectNumerators ∧ WalkNumerators. The 23
aggregate comparisons in retain_union are insufficient for it.

Before submitting a closed computation, consider two measured rates.
The guarded arithmetic benchmark in Shrink2752 at e1f8cef68 checked
6144 elementary shifted comparisons in 543 ms or 11,315 per second,
and 128 packed 48-lane comparisons in 18.5 ms or 332,108 lanes per
second. [RetainFresh6](RetainFresh62752.md) reports 19.09 seconds
for 861 fresh columns after caching. These rates are for different
operations, not a claimed lower bound. For scale, at the first rate
the 5,644,223,401 rank terms and 4,405,257,655 price products of
[WalkBill](Uniform2754WorkerThreeWalkBill2752.md) §5 at q=28 alone
would cost 247 module-hours. Even at the second rate the same count
would cost 8.4 hours before constructing ranks, menus or fresh
entries. Computing just the 1,462,773 states at the end of six
and 5,271,840 fine terms in the [direct replay](Uniform2754WorkerThreeGroupedPair2752.md)
at the scalar rate is 9.9 minutes if each took only one elementary
comparison. At the fresh-column rate it is 41.5 hours. Neither
scenario includes constructing tickets, the seven moves or folding
the 1,631,030 ordinary fee rows. No evidence supports attempting a
monolithic reduction of the existing list evaluators on this host.

The full direct Python replay matched all 26 ceilings and the
directLimit floors with minimum slack 6.929616798878916e−8 in
millionths at q=22. Row digest
`010f49ab0e7b8bac5861187c2ce22435c42a65eee5cf771eea9c847f71e82ae3`.
At q=6 the exact Walk replay returned the three expected separate
ceilings. Neither replay proves that the Lean numerator is bounded by
a supplied numeral. An evaluator certificate has to prove the bridge
to the actual sums in addition to checking the final comparison.

### Preserve separate Walk caps in one valuation

For q≥6 let a,b,c be the three scoreContent values and A,B,C their
firstLimit caps. Put R=A+B+C+1. We need a≤A, b≤B, c≤C separately.
Use weights (R²+1,R²+R,R²) in unionScore. By unionScore_eq the
one result is

    P = a + R (b + R (a+b+c)).

Check P<R³ before reading either lower digit. This check is the
key difference from a plain radix packing. If a+b+c≥R then
P≥R³ by nonnegativity, a contradiction. Consequently a,b and c
are all less than R and the division algorithm reads

    a = P % R
    b = (P / R) % R
    c = P / R / R − a − b.

Require these values at most A,B,C respectively. Conversely the
three desired inequalities imply a+b+c<R, hence P<R³ by successive
base-R bounds, and make all the tests pass. This even works when
all allowances vanish, since then R=1. A naive triple with weights
(1,R,R²) alone fails. At A=0, B=1, C=0, R=2 the scores (2,0,0)
would be read as (0,1,0), passing all caps despite a>A.

Combine a direct check on packedNat for each load from three and this
one protected Walk check for each load from six. The conjunction is a
single Boolean fold over all 28 indices, with no external score table.
A successful check suffices for DirectNumerators by direct_checked
and the pooled and packed equalities, and for WalkNumerators by
walk_checked and the three recovered digits. It is important to use
the actual weighted evaluator, not a packed numeral supplied by a
generator without its valuation proof. This optimization shares terminal
pricing while retaining all width conditions. It does not eliminate
the cost of constructing the prefix populations.

[SourceTriple2752](../../src/SourceTriple2752.lean) proves the protected three-cap test iff all individual bounds, including a zero total allowance.

[SourceCertificate2752](../../src/SourceCertificate2752.lean) combines all 95 inequalities in one Boolean test and proves the conditional certificate_sound bridge to DirectNumerators and WalkNumerators. The complete Boolean evaluation remains open.

### Kernel feasibility pilot

At t=2 the exact check numeratorRow reduces by definition to the
single 3-load direct inequality. There is no Walk component there.
For the first required Walk input t=5 use checkWidths, including
all three q=6 widths and no direct component. These are the smallest
nonempty evaluations of the two respective procedures. Use the same
Boolean definitions as the full checker. In each case reduce to true
by decide +kernel with a finite heartbeat budget. Failure by an
opaque operation calls for an executable equivalent of that operation,
and resource failure calls for reducing the underlying procedure
before increasing load. Keep either failure distinct from a failed
numerical inequality. Neither pilot alone implies a larger load.

[Direct pilot](../../src/SourcePilotDirect2752.lean) and [Walk pilot](../../src/SourcePilotWalk2752.lean) attempt those two tests. Both are unvalidated diagnostics.

### Pooling before regular column expansion

Fix u,b,q. For a batch xs of weighted outputs write P(w) for the
natural polynomial obtained from blockMass w by substituting X for E
and X^(q+1) for L. All palette exponents and case distinctions are
independent of X. Thus P(w).eval R is the original block at R,R^(q+1).
Put S = sum over xs of weight times P(state), U = 1 + S.eval 1.
For every natural r, including r beyond the degree,

    S.eval U / U^r % U = value (fun x => incoming u b q x.2 r) xs.

Indeed packed_digit gives the coefficient at r on the left, even for
U=1. Distribute coefficient extraction through addition and constant
multiplication, then apply packed_digit in reverse at each state's
own radix. No two-variable degree claim is needed. Both sides use
the very same substitution even for a malformed state.

The prefix is (inc,k,x,y,tx,ty). It determines the guard k+x+n ≤ q
and the entire rowKey for every n. For a homogeneous nonempty batch
passing inRange throughout, evaluate columns just once at the first
prefix with the pooled digit function above. For every column price F
this preserves value compared with expand (regularGood u b q).
Proof by batch induction with fixed representative: the empty digit
vector prices at zero, and weighted vector addition preserves value
by distributing through concat twice and using column_eq. The tail
may be empty. For other batches fall back to regularGood expansion.
Partitioning recursively by any prefix hash preserves the same value
by partition_eq and append_eq, including hash collisions. This is a
saving in digit and column counts. Larger pooled radices may offset
it, so timing is required before choosing it as the default.

[SourceBlockDigit2752](../../src/SourceBlockDigit2752.lean) proves pooled_eq at every digit for weighted batches, with no state validity hypotheses.

[SourcePrefixColumns2752](../../src/SourcePrefixColumns2752.lean) proves preservation of every column price for one guarded prefix group. A small standalone model checked swap, fixed and align with a scalar digit oracle.

[SourcePrefixRadix2752](../../src/SourcePrefixRadix2752.lean) extends the guarded pooling result to arbitrary batches and appends fresh inputs, independent of hash collisions.

The optional --profile flag of [SourceRowContent2752.py](scripts/SourceRowContent2752.py)
reports regular candidate slots, pooled candidate slots and input states.
The second list counts individual digit bits, individual input word bits,
pooled digit bits with and without removing common factors (raw first),
then pooled input word bits in the same order. Use the bit length of
the coefficient sum per block and reserve 1+(q+1)(q-k-x) positions
for each input word. These are capacity estimates, not measured memory.
Concatenating stdout for loads 6 then 9, each with --profile and default
width 16, gives SHA256
`cdbe0e3021d1d680a08396f273720e6eb31499e3407033a560004cd41ee28c93`.
At load 9 block 6, candidate slots fall from 579378 to 63692 but
input capacities rise from 16830488 to 2059104578 bits (882298142
after removing common factors). Keep this route optional.

### Dynamic bit positions for individual blocks

For a single state take d = log2(blockMass w u b q 1 1) + 1.
By Nat.lt_log2_self the total coefficient mass is strictly below
2^d. Apply packed_digit to the same block polynomial as above.
Rewriting (2^d)^r as 2^(d*r) converts division into a right shift
by d*r. Reducing modulo 2^d gives exactly incoming u b q w r by
block_coeff, for every r. Replace just this vector in regularColumns.
Function extensionality gives equality of lists, so all subsequent
folds and sorting are unchanged. Unlike the pooled version the width
does not depend on the incoming weight. This also works without an
upper limit on q or any tag premise.

[SourceShiftBlock2752](../../src/SourceShiftBlock2752.lean) replaces individual incoming digits with exact shifts and proves equality of the whole forward batch at every step.

### Shifted all-width evaluator

Standalone Lean v4.33.1 tests with u=16, b=4 used eight states indexed
by i=0..7, with k=x=1, y=2+i%3, z=i%4, tx=0, ty=2, tz the indicator
of z>0. At each state sum all digits for e+l≤q−2 and compare the sum
over states with the sum of blockMass at (1,1). Both variants passed
with no axioms. At q=12 the kernel took 69.6 ms shifted and 130 ms
original (460718080 bytes peak sampled process RSS). At q=28 it took
316 ms shifted and 1.68 s original (623181824 bytes). These are
individual block timings only.

Substitute runShift for runContent in the second unionThree argument
of unionScore. The new score equals the old one by function
extensionality and runShift_eq applied at 7 for each configuration.
Substitute this equal score at every checkWidths and keep the direct
test unchanged. The whole Boolean therefore equals numeratorCertificate
and has the same soundness theorem. This will allow the measured
shift implementation to be selected without changing any threshold.

[SourceShiftCertificate2752](../../src/SourceShiftCertificate2752.lean) substitutes the shifted evaluator in the one all-load Boolean and proves shift_sound. Evaluation to true remains open.

### Removing the saturated tail before packing

For the direct packed path let h=j+b, a=K−j, T=q−K−b−p−l.
Split W into the restriction c<6 and its complement on [0,h].
For c≥6 in this interval the full cell is

    2^74 · 8^(h+l+T) · feeRead F q a p 0.

Indeed pulseScaled cancels 8^c, leaving the y=0 summand only.
For s≤a split 8^(h+(a−s+l)+T) as 8^(h+l+T) times 8^(a−s).
The s sum is precisely feeRead at zero because seriesRead at zero
is its constant term. Thus multiply the displayed scalar by the
sum of W over c≥6 and skip the fee calculation when that sum is zero.
In particular this expression never needs to form an artificial c=6
cell when h<6.

For the remaining digit feed spanPoly the restricted weight
V(c) = W(c) for c<6 and zero otherwise. Replace weightRead by the
sum on the filtered range c<6, skipping any W(c)=0 before computing
its price series. Distributivity and sum_filter prove equality
at every radix. Choose d=log2(spanRead(V,1))+1, and B=2^d.
By packed_digit, a shift by d·(q+h+a+l+T) followed by reduction
modulo B reads the desired coefficient. Adding the scalar above
restores the full spanDigit by splitting the c sum. This avoids
packing any reversed price series for c≥6. It also removes the
weight of those rows from the radix bound.

[SourceTailConstant2752](../../src/SourceTailConstant2752.lean) splits off all counts at least six as one scalar multiple of feeRead evaluated at zero.

[SourceShortSpan2752](../../src/SourceShortSpan2752.lean) proves that retaining only c below six in the shifted extraction and adding the scalar tail recovers the original span digit.

### Joint substitution of both short evaluators

In packedRear substitute shortCost at each actual raw fee row, with
h=j+b, a=K−j and T=q−K−b−p−l. shortCost_eq has precisely these
indices, so this equality holds for both branches, including the
nonempty-mask sum. Lift through the sums in packedCost and packedRead
and the value of the front batch by function extensionality. The
resulting direct numerator equals packedNat. Replace only packedNat
in shiftRow by this expression. By congruence through List.all and
shiftCertificate_eq the result is exactly numeratorCertificate.
Its reduction to true would suffice for all 95 conditions by
certificate_sound. No inference here needs a monotonicity property
of either evaluator.

[SourceReduced2752](../../src/SourceReduced2752.lean) combines both shortened evaluators and proves reduced_sound conditional on one Boolean. Full reduction is outstanding.

### Horner evaluation of both inner series

A standalone model used L=0 for the extra thermal exponent l,
W(c)=floor(2^490/(c+1)), gridRow(s,y)=floor((2^(64+5s+8y)+y)/(2y+s+1)),
and priceTick(c,i)=floor((2^74+c)/(i+1)^3) for c<6, with the exact
pulse for larger c. Times below are single Lean 4.33.1 kernel samples
in ms, with list sums replacing Finset sums. Each compared with an
independently computed integer. All six equalities in each trial
used no axioms. Peak sampled RSS was at most 562610176 bytes.

| q,a,h,T | full | short | full Horner | short Horner |
|---|---:|---:|---:|---:|
| 12,3,8,1 | 36 | 39.4 | 22.9 | 27.5 |
| 28,5,21,2 | 212 | 94.2 | 137 | 62.1 |
| 28,13,4,11 | 107 | 123 | 81.3 | 79.9 |

The short path alone does not win in every case. For both inner
series form the right fold on List.range n with step
(i,z) ↦ f(i)+r·z. For arbitrary final accumulator z, its value is
the sum over i<n of f(i) r^i plus r^n z. Induct on n. The successor
appends n to the list, hence substitutes f(n)+r z for z in the
inductive hypothesis. Distribute, use pow_succ and sum_range_succ.
With n=N+1 and z=0 the result is seriesRead N f r, including r=0.
Replace that inner sum in both feeRead and shortRead, then use
their equalities under shortSpan, shortDigit and shortCost. This is
an arithmetic microbenchmark, with no claim about the total price
of the inputs or a universal speedup.

[SourceHorner2752](../../src/SourceHorner2752.lean) uses Horner folds for the two inner series and proves equality to shortCost at every input.

### Correction to the prefix continuation

The pairedStep in commonPrefix calls Cohorts.planned. Its callback
takes exactly (i+j+l,i,p), where (i,p) comes from the first dual
scan, (j,w) from the second and l from the free scan. The second hit
count w has already affected the second scan weight and is discarded
only at the callback. The initial transcription used the different
five-argument Offset.planned at plan_eq and overapplied scatterPair.
That is ill-typed. Use Cohorts.planned and three arguments throughout
both evaluations. In plan_eq the last use of free_eq at l now needs
only the pointwise identity at (i+j+l,i,p). The second dual scan
still sums all w. Neither the paired state transition nor its charges
change.

[SourceScans2752](../../src/SourceScans2752.lean) and [SourceScatter2752](../../src/SourceScatter2752.lean) now use this same three-argument callback in plan_eq and scatter_eq. The previous submissions have been superseded.

### One binomial word for the last three prefix counts

Fix the first dual scan outputs i,p. Let A=s.three,
B=s.base.three−s.three and n=q−s.base.size. The next three indices
u≤A, v≤B and z≤n affect the continuation only through t=u+v+z.
Their combined polynomial is

    P(X)=(1+4X)^A (1+2X)^B (d+rX)^n d^(q−n).

Indeed its binomial expansion has weights choose(A,u)4^u,
choose(B,v)2^v, choose(n,z)r^z d^(q−z) multiplied together at
X^(u+v+z). Here n≤q and z≤n, so the exponent split holds even if
d=0. There is no need for s.three≤s.base.three. Use A+B+n as the
degree bound, without replacing A+B by s.base.three on bad states.

Take b=log2(P(1))+1. Evaluate the four factors once at X=2^b.
The digit at offset bt of width b is the coefficient by packed_digit.
For an arbitrary continuation G sum digit(t) G(t) for t≤A+B+n.
Expand the coefficient of the formal triple sum using coeff_C_mul
and coeff_X_pow and commute the t sum inside. Only t=u+v+z remains,
which lies in range. This recovers the old nested scans exactly.
For the dense evaluation take G(t)=pairNat(...,i+t,i,p).
For the sparse evaluation use a single branch on t with those
digit weights and scatterPair(...,i+t,i,p), then apply branch_eq
and scatterPair_eq. The old arithmetic argument is i+(u+v)+z,
equal by associativity. The first dual scan is unchanged. The
number of potential callback calls per i,p drops from
(A+1)(B+1)(n+1) to A+B+n+1 before any zero skipping.

[SourceBinomial2752](../../src/SourceBinomial2752.lean) proves the closed product evaluation and each extracted prefix digit for n at most q.

[SourceBinomialScan2752](../../src/SourceBinomialScan2752.lean) proves prefix_fold by exchanging finite sums, then proves the fused scatter has identical value under every continuation.

### Carrying the binomial word through the shared prefix

The standalone q=28 scan benchmark uses r/d=481/480 and
G(t)=floor((2^500+i)/(t+1)) for cases i=0,1,2. At (A,B,n) equal
to (0,5,15), (1,7,12), (1,1,3) the old kernels took 10.3, 15.6,
1.71 ms and fused kernels 3.02, 3.04, 1.88 ms. All six matched
the independently summed integers without axioms, peak process
RSS sampled at 430751744 bytes. This tests the arithmetic in
isolation, including the small case where it loses.

Batch equality would be too strong because the two scans emit in
different orders. Instead use equality of value for every natural
continuation. A step first expands by fusedScatter and then groups
by stateCode. By radix_eq, expand_eq and fusedScatter_eq its value
at F is the value on the input at s ↦ value F (scatter s).
Apply that identity three times at stages 4,5,6 in reverse valuation
order to recover startThree. By append_eq and scale_eq the same
equivalence holds at pooledStart. Induction on p proves the resulting
last p fused steps value at T equals the initial value at prefixNat
with length p, by scatter_eq. Taking p=4 gives the pooledEnd
valuation at every T. Apply this to terminalNat, using jointRead_eq
to price the columns. Replacing the direct numerator by this sum
preserves the all-load Boolean by pooledNat_eq and packedNat_eq
through the existing jointNat equality.

[SourceFusedMove2752](../../src/SourceFusedMove2752.lean) specifies the continuation explicitly in fusedScatter_eq and proves the first three and remaining four stages preserve valuations.

[SourceFused2752](../../src/SourceFused2752.lean) connects the fused seven stages and Horner cells to the shifted Walk check. fused_sound still requires the Boolean evaluation.

### Walk terminal transpose without a degree assumption

In lanePrice put b=q−w.k, A=w.x, P=min(25,b). Write i=p−t,
j=D−k. The triangle identity for arbitrary natural F is

    ∑_{p≤P} ∑_{t≤p} F(p,t)
      = ∑_{i≤P} ∑_{t≤P−i} F(i+t,t).

Induct on P. In the successor step split off t=P+1−i from each
old inner range, and include the new i=P+1 singleton. These extra
terms are the new diagonal in reverse order, so sum_range_reflect
makes them exactly the new outer term. Apply this again to D,k at
bound b−p. Replace pay(x,y) by xy extensionally.

For each i the original guard becomes i+A≤b and t≤A. The other
bounds become t≤P−i, j≤b−i−t, k≤b−i−t−j. Extend j to b−i
with a guard i+t+j≤b, then swap the t and j sums. With
p=i+t, D=j+k and H=min(q,s+p)+(q−s−b+A−t)−k, define

    V(i,j) = sum over admissible t,k of
      hot(false,t,k) fee(d,m,r,b,s,p,t−1,H,D)
      + hot(true,t,k) fee(d,m,r,b,s,p,t,H,D).

The result is the sum of cold(q,d,w,i,j) V(i,j) over i≤P,
j≤b−i, i+A≤b. Do not truncate j to b−i−A without a support proof.
For hot, all four flags passed to allowed after the first two
are false. The cold and warm constraints reduce to 0≤w.z and
0≤w.y, and hotPack uses only w.x and the first two flags. Thus
replace w by (w.k,w.x,0,0,w.tx,0,0) throughout V. The dot can
reuse V across all y,z,ty,tz. The same formula works for any
tariff and every natural state, including malformed inputs.
The cold coefficient stays outside both inner sums. It can be
checked for zero before the corresponding V is evaluated.

### Support for the installed Walk transpose

The existing LightLaneTranspose.evalLanes_triangle already supplies
the preceding reindexing and a smaller triangle given two support
premises. Use its actual namespace Radius.Sources. For q≤28 and
A≤b, recover both premises from LightLaneSupport.coldRows_zero
and hotRows_zero applied to restore w, converting by Terminal.cold_eq,
hot_eq and quiet_eq. The hypotheses i≤25 and t≤25 imply the
required radix bounds of 28. Outside these conditions keep lanePrice.

To instantiate the theorem at any natural tariff, take its callback
at p,t,quiet,D,k with y=t for quiet and y=t−1 otherwise and the
same H as above. Expand both sums into Finset ranges and use
pay(x,y)=xy. This proves equality at the packed state and does
not depend on the tariff being the particular semantic ledger.
The surviving ranges are i≤min(25,b−A), j≤b−A−i, t≤min(A,25−i),
k≤A−t. In the common case s+b≤q the expression for H simplifies
to q−b+i+A−k since p=i+t≤b and s+p≤q. Then p+D≤b,
q−b+p≤H and H+D≤q by the triangle bounds. In particular the
factored tariff cannot take its fallback on a surviving term
in this case. No claim about s+b>q is necessary.

[SourceLaneIndices2752](../../src/SourceLaneIndices2752.lean) proves the factored domain and simplified recent-count index for every supported summand. Standalone check passed.

[SourceLaneTriangle2752](../../src/SourceLaneTriangle2752.lean) converts the packed lane price to the supported cold and hot triangles for an arbitrary tariff, using the existing LightLaneSupport and LightLaneTranspose results.

### One recent-count argument in the factored callback

On the supported rectangle above, H−(q−b+p) =
(q−b+i+A−k)−(q−b+i+t)=A−t−k since t+k≤A.
Consequently the last argument of tariffNum is independent of s,
the old k of the state and both cold exponents. Set p=i+t, D=j+k,
use y=t−1 or t according to the quiet bit, and call tariffCeil on
the same numerator directly at A−t−k. Equality to callback follows
by indices, the guard of Products.factored and the subtraction
identity. Apply range congruence twice to triangleKernel. Use pay
for both hot products and the outer cold weight. Canonicalize the
hot profile with applyState, which preserves its value by state_eq.
Apply this fast path only if q≤28, A≤b and s+b≤q. The old lanePrice
handles other inputs. The resulting function equals lanePrice of
Products.factored everywhere. Function equality allows substitution
into lastPrice for both branches of unionScore.

[SourceLaneKernel2752](../../src/SourceLaneKernel2752.lean) proves the normalized hot kernel agrees on the supported triangle, directly using tariffNum at A−t−k.

[SourceLaneUnion2752](../../src/SourceLaneUnion2752.lean) replaces both terminal price branches by the supported dot and proves equality on every input, with the original fallback elsewhere.

### A single central coefficient for the entire Walk tariff

Set N=D+a+L+on and assume z≤L. Write H=2048+8X, C₀=2048+X
and S(n,f)=∑_{i≤n} f(i)X^i. Reverse each price column T(j,·)
at N, giving R_j=S(N,i↦T(j,N−i)). The proposed natural polynomial is

    F_v = ∑_{i≤a} descend(a,i) H^(a−i) S(D+i,B(v,i,·))
    G_v = ∑_{j≤on} P(v,j) 2048^j H^(on−j) R_j
    M   = C₀^(L−z) H^z ∑_{v<masks} F_v G_v.

The coefficient of X^N in M is exactly Products.tariffNum at z.
This handles arbitrary tickets, prices, masks and ledger, including
any clipping in basePrice. The ceiling is applied only after the
whole contraction.

Proof. For y+n≤N, k≤n, the coefficient at N−y of
C₀^(n−k) H^k R_j is sleepy(T j,n,k,y). Induct on n, generalizing
k,y. At zero use the reversed coefficient. For k=0 peel one C₀.
For k>0 peel one H. The constant part multiplies by 2048 and the X
part contributes 1 or 8 at N−(y+1), exactly the two recursive terms.
In the successor case y<N so no lower coefficient is lost.
Distribute products through all finite sums. For fixed v,i,y,j the
ticket monomial shifts the requested coefficient to N−y. Take
n=L+(a−i)+(on−j), k=z+(a−i)+(on−j). Then n−k=L−z, k≤n and
y+n≤N since y≤D+i. Apply the induction. The remaining scalars
are precisely descend(a,i) B(v,i,y) P(v,j) 2048^j, so
RetainTariffProof2752.tariffNum_eq finishes.

For evaluation set b=log2(M(1))+1, U=2^b. Evaluate the displayed
formula at U, shift right bN places, reduce modulo U. packed_digit
gives the coefficient with no carry assumption beyond the chosen b.
The factored callback has N=q and z=A−t−k≤b₀−p−D=L where b₀ is
the lane budget, by i+j+A≤b₀. Here i,j denote the two cold indices.
This replaces the intermediate sleep triangles, lifted front,
correlations and both binomial transforms by two short sums per mask
and one extraction across all masks.

[SourceSleepIndex2752](../../src/SourceSleepIndex2752.lean) identifies the two-rate sleepy recurrence with a reverse-price coefficient at N−y.

[SourceTariffIndex2752](../../src/SourceTariffIndex2752.lean) identifies the central coefficient with the complete pre-ceiling tariff sum using tariffNum_eq.

[SourceTariffDigit2752](../../src/SourceTariffDigit2752.lean) reads the whole pre-ceiling tariff as one digit at a sufficient power of two and skips zero rank weights.

### Selecting the central coefficient in the all-load check

A standalone Lean model compared tariffDigit with tariffNum using
B(v,i,y)=floor((2^500+v+i)/(1+y)), P(v,j)=floor((2^200+v)/(1+j)),
T(j,y)=floor((2^2350+j)/(1+y)). For two masks the sampled kernel
times in ms were as follows. Each timed reduction checked the residue
modulo 10^10 against a Python evaluation.

| D,a,on,L,z | old | digit |
|---|---:|---:|
| 1,1,2,2,1 | 93 | 21.2 |
| 3,2,4,3,2 | 117 | 25.8 |
| 5,6,9,8,5 | 408 | 46.2 |

For 16 masks on the last tuple a separate decide +kernel theorem
checked full natural equality in 1.42 s kernel time, sampled process
peak 793591808 bytes. All seven checks reported no axioms.
The inputs are synthetic and dense. Actual bank costs remain open.

Inside quoteAt take z=A−t−k and L=b−(i+t)−(j+k).
Since i+j+A≤b, z≤L. Replace tariffNum by tariffDigit using
tariffDigit_eq before applying tariffCeil. The existing quoteAt_eq
then goes through unchanged. By laneUnion_eq this substitution
preserves shiftWidths. Replacing shiftWidths by that expression
in fusedRow gives the same Boolean on every load, and hence the
same implication to the 95 inequalities.

[SourceCentral2752](../../src/SourceCentral2752.lean) selects the central digit in SourceLaneKernel2752 and propagates its equality through both Walk branches to central_sound. The remaining numerical goal is centralCertificate = true.

### Removing the high ranks from the central Walk digit

Take T=basePrice(ledger), K=(1020·32400²)^79. For j≥6 one has
T(j,y)=K if y=0 and zero otherwise. Hence for all n,k,y,

    sleepy(T j,n,k,y) = 2048^n · (if y=0 then K else 0).

Induct on n with arbitrary k,y. The y+1 term is zero even in the
k=0 branch. Thus the high ranks only see B(v,i,0). In tariffNum_eq
split P into P₀ equal to P on j<6 and zero elsewhere, plus the
complement. For j≤on, the factor 2048^j multiplies 2048 raised to
L+(a−i)+(on−j). This gives 2048^(L+on) times 2048^(a−i), with
no dependence on j. The entire high contribution therefore equals

    K · 2048^(L+on) · ∑_{v<masks} tail(v) ticketRead(D,a,B,v,0),

where tail(v) is the sum of P(v,j) on 6≤j≤on. Indeed readSeries
at zero returns the constant term. Compute tariffDigit only with
P₀ and add this scalar **before** applying tariffCeil. This also
handles on<6 with an empty tail and z at either endpoint. In the
per-mask loop skip the constant-ticket calculation on zero tail.
The new packed part needs no reversed price series above rank five.

[SourceRankTail2752](../../src/SourceRankTail2752.lean) reduces sleepy to a pulse for all ranks at least six and isolates the tail mass at a fixed ticket index.

[SourceLowTariff2752](../../src/SourceLowTariff2752.lean) adds the exact high-rank scalar to a packed calculation using only six rank rows, prior to any ceiling.

### Wide Walk rows without basis emissions

In a separate tariff benchmark set T(j,y)=pulseBase at y=0 and
zero elsewhere for j≥6, retaining the previous synthetic functions
below six. At 16 masks and tuples (D,a,on,L,z) equal to (5,6,9,8,5),
(2,3,20,3,1), (3,1,5,3,2), central versus low-rank positivity tests
took 139/170, 126/104 and 44.8/47.2 ms. Full equality passed in
each case. Retain the central default pending representative data.

For a regular row with n+1 input masses V(e) and c=k+n, the large
fallback emits one full destination list per basis vector. Use the
same basis words A(e,h,t)=cachedBill(...,basis e,h,t) without
emitting their individual destinations. For fixed h,t let

    P(X) = ∑_{e≤n} V(e) ∑_{s≤c} read(1363,s,A(e,h,t)) X^s.

The sum of its coefficients is at most
(c+1)·2^1363·∑V. This is a bound on the read digits even for an
arbitrary input word. Choose b by rounding one plus the binary
logarithm of the bound up to a multiple of 512. At radix 2^b form
P by scalar multiplication and addition of respaced basis words.
Read its s-th digit. By packed_digit it is exactly the weighted
sum of the old s-th digits. Only n,c,V determine b, so the same
b serves all flags and tags.

At any destination price, distribute through the column sum. The
price function of step at each fixed s,h,t is independent of e,
including the reset at s=c. Exchange s and e, sum over tags and
flags and restore the original common multiplier. The value is
therefore exactly the value of concat over e of the scaled basis
rows. There is no size premise on V. Use this only in the fallback
or after content removal. No new correctness claim about the
matrix or its packed digit widths is needed. For e≤n the basis
word simplifies to cacheLane for n≤5 and matrix times stretch for
n>5 by the singleton sum identity.

[SourceWideDigit2752](../../src/SourceWideDigit2752.lean) proves that a single widened word recovers every sector of a weighted sum of arbitrary basis words without a mass cap.

[SourceWideEmit2752](../../src/SourceWideEmit2752.lean) proves wideEmit_eq for every destination valuation, including the reset at s=c.

[SourceWideFallback2752](../../src/SourceWideFallback2752.lean) replaces the large fallback only and proves wideVec_eq without a load or mass hypothesis.

### Collect split rows after reading their digits

Run SourceRowContent2752.py with --wide at loads 6, 9, 12 in that order
(default width 16). Concatenated stdout SHA256 is
38429665417920ce72bd188ad33181912e6194570fe7871403ba3ad80aea8384.
The largest reduced entries have 600, 826, 1056 bits respectively.
No row reaches the basis fallback here. Combining both halves instead
would reduce the 10050, 57038, 198736 row emissions to 10042, 48869,
152469, counting nonempty input rows before dropping zero outputs.

For the split case keep the cached low and high bill words A and B.
For each tag and sector s send a single coefficient
read(1363,s,A) + 2^590 read(1363,s,B), skipping the entire tag if
both words vanish. This addition is outside the packed word and
requires no carry hypothesis. The destination depends only on s,
the common window, tag, flag and load. Distributing its price over
the two summands and commuting the common outside multiplier with
2^590 recovers cachedSplit for every price. For larger entries use
wideVec and for smaller entries use the original cached row. Consequently
this substitution also commutes with the common content factor, and
the same bundle and stage induction proves equality for all loads.

[SourceWideSplit2752](../../src/SourceWideSplit2752.lean) combines both halves at each destination and proves equality for every output price.

[SourceWideRun2752](../../src/SourceWideRun2752.lean) propagates the equality through every stage up to seven for all prices. A no-import dense synthetic check with 16 pairs of 29 digits and linear sector prices took 371 ms combined versus 890 ms split in separate kernel measurements. Both checks used no axioms.

[SourceWideCertificate2752](../../src/SourceWideCertificate2752.lean) uses the combined emission in the single sufficient Boolean for all 95 comparisons. Reduction of this Boolean remains open.

### Pool ordinary walks before stage five

For b ≥ 5, num(u,b)=1 and den(u,b)=4096. Thus blockMass and incoming
are width independent. In the narrow case kind(u,b) depends only on b,
and in the broad case PairLite.calcTerm only uses u through starts(u,b)=0.
Consequently both ordinaryPrice and freshPrice agree with their
width-16 versions as functions, for every continuation price.

For width i let X(i,b) be jointRun at b with configuration s(i),
Y(i,b) its youngList at b, and c(i,b) its multiplier. Assume all loads
equal q ≤ 28 and all widths at most 64. Start Z(5) with unionThree of
X(i,5) using weights w(i). For b=5,6 apply jointMerge at 16 to Z(b)
and the concatenation over i of scale(w(i)c(i,b),Y(i,b)), then
radix-collect. For any F the resulting value is the sum of

* the ordinaryPrice at 16 on Z(b), and
* the three w(i)c(i,b) times the freshPrice at 16 on Y(i,b).

Indeed after rendering, the fresh term is a linear valuation on entries.
Split it across concatenation and scaling first. On each Y(i,b) use
member_young at its original width to obtain the digit bound, then
columns_eq at width 16. Equivalently compare the merged values for
one young list at a time with empty ordinary input and use the
width independence of the bill. The ordinary term follows by the same
regular_value as for merged_scaled. Applying the induction hypothesis
to the ordinary continuation shows value(F,Z(b+1)) equals the weighted
sum of value(F,X(i,b+1)). The base follows from unionThree_eq.
Fresh starts at seven still enter separately. No assertion of equality
of list order or of width-specific starting populations is needed.

The benefit depends on the size of w. For a very large combined vector,
each destination may instead be computed by summing V(e) times the
1363-bit digit of its cached basis word over e. This removes the wide
multiplications in collected. Distribute the destination price over
this sum and exchange e with the sector index to obtain wideEmit_eq.

[SourceLate2752](../../src/SourceLate2752.lean) identifies all ordinary and fresh continuation prices with the width-16 prices from stage five onward.

[SourceLateEntries2752](../../src/SourceLateEntries2752.lean) handles all three young lists in one merge, retaining each original multiplier and mass function.

[SourceLatePool2752](../../src/SourceLatePool2752.lean) proves a pooled run through stages five and six has the original weighted value for every continuation. On a dense synthetic 9 by 17 block with 5000-bit radix exponent, separate, direct pooled and widened pooled arithmetic took 3.32, 4.87 and 6.81 ms before grouping. All three kernel test equalities used no axioms. Pooling remains optional.

### Shorter grouping by branching on observed keys

The value theorem for radix needs neither sorted order nor complete
aggregation of equal keys. Take the first key x of a nonempty batch.
Scan for a key y with a different index and choose bit
log2(index x XOR index y). It separates those two witnesses. If no
such key exists, finish by folding push over the batch. Otherwise
partition once at the chosen bit and recurse on both parts with
decreasing fuel. Using fuel 27 for state and 26 for row matches the
existing index sizes. Even on arbitrary indexes and at zero fuel the
fold still preserves value by push_eq. Every internal node preserves
value by partition_eq and append_eq. Singleton leaves are already
folded. Applying the observation at index(row,e)=rowIndex(row)
also works with different e at a leaf since attach preserves the
price of each bump. Collisions can affect runtime only.

Another option is to use the existing radix bits in descending order
but return immediately on singleton batches. A third variant mixes
the key by multiplication with a fixed odd constant before descending
to put variation in the high bits. All three obey the same invariant.
Measure kernel costs of scan, split and singleton handling before
choosing a replacement.

[SourceAdaptive2752](../../src/SourceAdaptive2752.lean) preserves every batch valuation with adaptive splitting. For 64 synthetic entries keyed by 131072j + j mod 5 with j = 17i mod m, m=64,16, the 27-bit reference took 265,140 ms and adaptive took 54.1,70.3 ms. The standalone checks used no axioms for radix and only propext for adaptive.

[SourceAdaptiveBundle2752](../../src/SourceAdaptiveBundle2752.lean) lifts adaptive_eq through vector attachment with the original per-column prices.

[SourceAdaptiveRun2752](../../src/SourceAdaptiveRun2752.lean) groups rows and states adaptively while preserving every continuation through stage seven.

[SourceAdaptiveCertificate2752](../../src/SourceAdaptiveCertificate2752.lean) uses witnessed bits for both row and state grouping including both terminal unions. The single sufficient condition is adaptiveCertificate = true.

### Direct grouping and the remaining binomials

Apply adaptive_eq with stateCode at the three initial transitions,
the pooled start and the four remaining transitions. For the latter,
induct on depth with arbitrary starting batch. After expanding one
transition, both grouped batches have the same value at the price
obtained by composing continuation and scatter. Apply the same identity
with countIndex to firstMix, nextMix and frontBatch. This preserves
each terminal mask separately before either mask or depth summation.

At the root, second mix and last rear sum one may replace choose(n,k)
by descFactorial(n,k)/k! for all naturals. The product of k descending
factors counts ordered injections, each k-subset giving k! orderings,
and both sides vanish when k>n. Thus division is exact and requires
no side condition. Compare kernel timings on the full triangle to 28
before selecting that replacement.

[SourceAdaptiveMove2752](../../src/SourceAdaptiveMove2752.lean) applies adaptive grouping to direct starts, transitions and both mixes. A standalone full triangle through n=28 reduced in 22.6 ms with factorial quotients versus 32.3 ms by Pascal recursion, both without axioms.

[SourceQuick2752](../../src/SourceQuick2752.lean) combines adaptive grouping for direct and Walk evaluations in quickCertificate. The implication quick_sound still requires Boolean reduction.

### Direct mix coefficients from the same prefix word

In picks(N,g,m,r), set y=min(N,g) and z=min(y,m). The expression
is the coefficient at r of
(1+4X)^z (1+2X)^(y-z) (1+X)^(N-y).
Indeed for fixed choices x and w in the first two factors the only
possible last choice is r−x−w. If r<x+w the contribution vanishes.
If r≥x+w and r−x−w>N−y it also vanishes by choose_eq_zero_of_lt.
In every other case that term occurs exactly once. This proves the
formula even beyond the degree and when g>N or m>g. Read it with
prefixDigit z (y−z) (N−y) (N−y) 1 1, whose bound at one is
5^z 3^(y−z) 2^(N−y). Substitute directly in firstMix and fastMix.
Their lists are equal coefficient by coefficient, hence no further
linearity argument is needed.

[SourceMixDigit2752](../../src/SourceMixDigit2752.lean) reads both mixes from the prefix word. For A=2, B=0 through 8, n=26−B and r=0 through 28 the standalone word check took 12.4 ms versus 291 ms for the double sum. Both evaluated to the sum of the values at one without axioms.

[SourceWordCertificate2752](../../src/SourceWordCertificate2752.lean) uses packed coefficients for both direct mixes in wordCertificate and derives both families of numerator bounds conditionally.

### Read a fixed choice of histogram powers

For each row let A,B,C be its three nonnegative linear polynomials.
Use C=0 in short mode. If every row has sum of its six entries at most
620000 and the total frequency is at most 2025, then for k+l+t=q≤28
the polynomial H=sum_i w_i A_i^k B_i^l C_i^t has
H(1)≤2025·620000^q<2^560. Thus its coefficient at j is the jth
560-bit digit of sum_i w_i digits(A_i)^k digits(B_i)^l digits(C_i)^t.
By ChainRimPack.batch, multiplying by choose(q,t) choose(q−t,l)
recovers precisely the digit at j+cell(q,l,t) of Bucket.read for
j≤q. This also works if t>0 in short mode. The right row then vanishes.

Guard evaluation by checking the row sizes, total frequency, l+t≤q,
q≤28 and j≤q. Fall back to the existing read outside these conditions.
This gives equality for arbitrary catalogues. The new evaluation uses
at most about 16 thousand bits per fixed triple instead of a
13.7-million-bit packet at q=28. Its tradeoff is about 435 products
per row if every triple is requested. Benchmark both dense and
sparse triple use before choosing.

[SourceFixedPowers2752](../../src/SourceFixedPowers2752.lean) proves the guarded slice identity. On a synthetic row with six entries (1021,141,103333,17771,17717,300123) and frequency 2025, summing j=7 across all 435 triples at q=28 took 89.7 ms versus 1.17 s, peaking at 434 versus 956 MB. Both tests matched the digit of 2025 times the 28th power of the sum without axioms.

[SourceSliceRead2752](../../src/SourceSliceRead2752.lean) proves guarded column_eq for all buckets in both read modes. The installed 144 buckets contain 10100 rows, with maximum entry sum 615600 and maximum total frequency 2025, within the bounds.

### Substitute guarded columns throughout a direct run

For mask m, sum over the same list of 16 flags as signedAt.
When mixSign(m,x)=0 use integer zero directly. Otherwise multiply
by the guarded column converted to an integer. The previous lemma
gives termwise equality in both cases. Hence numerator is unchanged.
The two signed lanes use either the first numerator or the second
minus the first. Their scales and upward rounding are unchanged.
Substitute the resulting equal aTick and dTick functions in
scatterPair, frontPeak and rearPeak. Equality of functions suffices
even for the maxima and for zero-weight deposits. Thus every direct
batch and the resulting Boolean are unchanged.

[SourceSlicePrice2752](../../src/SourceSlicePrice2752.lean) preserves signed histogram numerators and upward rounding in both price functions.

[SourceSliceDirect2752](../../src/SourceSliceDirect2752.lean) substitutes the smaller histogram evaluation in direct transitions, front prices and final prices, preserving batches exactly.

[SourceSliceCertificate2752](../../src/SourceSliceCertificate2752.lean) uses the fixed powers in sliceCertificate for all direct checks alongside adaptiveWidths. The remaining premise of slice_sound is sliceCertificate = true.

### The zero late-count maximizer on both terminal books

Fix u,b,m,k,l,t,j. Put H = Fin k ⊕ (Fin l ⊕ Fin t). Give the first
block status centered, the other two pending. Choose the latter
two blocks. Give the last block the late flag D, others false.
Here D is a Boolean parameter, independent of any release-layer
realizability. The product of lines is powers with total l+t and
late count t if D, zero otherwise, by factoring the three products.
Use the continuation F(i) = 1 if i=j and 0 otherwise. For j≤k+l+t,
unpack identifies its evaluation with the axis coefficient.

The lineSum proof applies with arbitrary chosen and late flags
(the step using gateEq and eligibility is not part of lineSum).
It expresses that evaluation as a sum over the SAME runs r for both D.
Each term is cut(D,r) times tariff(n,r) times the nonnegative
History2754.coeff (coeffNN) times F at the live count. By the
definition of gate, cut(true,r) ≤ cut(false,r). All unit fees
are nonnegative. Thus the same comparison holds for the plain
n=1 sum and n=0 sum. For the true split lane take the difference
of n=2 and n=0 sums BEFORE comparing. The common multiplier is then
(tariff(2,r)−tariff(0,r))/2, nonnegative by factorwise monotonicity.
This proves both splitTag inequalities and the plain inequality with
(l,t) replaced by (l+t,0) on the right. It does not infer monotonicity
of a difference from separate monotonicity.

For a listed catalogue with q=k+l+t≤28 and j≤q, Listed.exact
identifies the signed numerator with unitScale times this rational
coefficient. For split true use laneScale = 2·unitScale on both
sides. Both scales are positive but need not coincide. For d>0,
upwards(z,d,U)≤a iff z·U≤d·a for natural a. Indeed if z≤0 the
answer is immediate, otherwise the left side is
floor((zU+d−1)/d)≤a iff zU+d−1<d(a+1). Thus the rounded integer
prices have the same ordering. Suppression of the true lane at j=q
is identical for all t. Summing the two lane inequalities gives the
front claim. Induction on peakNat now replaces both maxima by t=0.
Use the installed certificates allRanks and HistU16B8N1.checked and
fall back to the original peak outside q≤28 and j≤q. This removes
the entire t loop and allows the two-line short packet throughout
the front.

[SourceLateFlags2752](../../src/SourceLateFlags2752.lean) separates the mask sum from the late-entry gate for arbitrary flags and proves nonnegativity of the tariff difference.

[SourceFlagOrder2752](../../src/SourceFlagOrder2752.lean) proves both the nonnegative weighted comparison and the comparison of differences, using the same three-block index type on both sides.

[SourceAxisOrder2752](../../src/SourceAxisOrder2752.lean) specializes the two run comparisons to an individual axis coefficient, giving plain_le and split_le for both flags.

[SourceRoundOrder2752](../../src/SourceRoundOrder2752.lean) proves minimality of upward rounding and compares rounded finalCost and splitPrice even with different denominators.

[SourceZeroPeak2752](../../src/SourceZeroPeak2752.lean) identifies front and rear maxima with the zero late-count price throughout the certified degree and index range, retaining the original maxima outside it.

[SourceZeroCertificate2752](../../src/SourceZeroCertificate2752.lean) specializes the single sufficient Boolean to use zero late counts for both installed terminal peaks. The reduction of zeroPeakCertificate to true remains open.

### Independent peak audit

[SourceZeroPeak2752.py](scripts/SourceZeroPeak2752.py) checks all
degrees 0…28, entry counts 0…min(q,25), output counts 0…q, 16 masks
and all nonzero late counts against the corresponding zero count.
It uses the existing independent rank generators at shift 500 and
checks each front flag separately, including the right endpoint.
The 268320 front and 134160 rear reference prices passed 2745600
and 1372800 comparisons, respectively. Output SHA256
096bbde945f873a67a98959f8e9f965b5c347978121d2473e815876ea6d9a36f.
This validates the simplification independently of the queue and
does not evaluate the full direct or Walk certificate.

### Contract selected hot rows before cold coefficients

For fixed k,E,L,x,tx,inc,fst put c=k+E+L, b=q−c.
Assume q≤28 and c+x≤q. The sector range is s=0,…,c, so s+b≤q.
Thus shortLanes always takes its triangular branch at the updated
state v with k replaced by c. Write the cold indices as
i≤min(25,b−x), j≤b−x−i. For each i,j define the cell callback to be
kernel at profile(v), i,j. It depends on no earlier counts or tags.
Calling lastRow with this callback on profile(w) performs the
entire weighted sum over sectors and masks at that cold index.
The original lastRow equals the sum of these new values multiplied
by cold(q,d,v,i,j). Indeed lastMask is linear in the cell value,
including all skip cases. Pull the two finite sums through the
sector and mask sums and then factor out the common cold coefficient.
All menu ceilings stay inside kernel.

The cold coefficient is identical for d=0,1 and identical for d=2,3,
since d occurs there only in the test d.val≤1. Hence just two
weighted terms are needed per i,j, with the sum of the two selected
hot values in each term. Normalize the projected state before the
sector and mask sums to allow reuse across y,z,ty,tz. If c+x>q,
lastWeight already vanishes. At q>28 fall back to the original price.
This is the two-array evaluation in WalkBill section 4 for exact
naturals, including arbitrary states and both start modes.

[SourceColdSum2752](../../src/SourceColdSum2752.lean) factors each guarded terminal cell into a linear sum over cold indices with a callback using the projected state.

[SourceSelectedRow2752](../../src/SourceSelectedRow2752.lean) moves the sum over all sectors and masks inside each hot row, preserving the original lastRow valuation.

[SourceTwoCold2752](../../src/SourceTwoCold2752.lean) combines the four tag prices into two cold sums and recovers the full previous price for arbitrary states. At q=28, counting x-tag choices as one at zero and four otherwise, summing k+E+L+x≤28 gives 130355 projected keys. The restricted simplex k+x+E+L+y+z≤28 has 55659787 keys including older counts and tags. The actual two constraints k+x+E+L≤28 and k+x+y+z≤28 allow 316240331. For each k,x, multiply tags(x) by (n+1)(n+2)/2 times the sum of tags(y) tags(z) for y+z≤n, where n=28−k−x. These are domain counts per starting mode, not measured runtime.

[SourceSelectedCertificate2752](../../src/SourceSelectedCertificate2752.lean) uses both cold sums for ordinary and fresh starts and both zero-count maxima in the single Boolean selectedCertificate. The check itself remains open.

### Restrict the terminal entry scan to its triangle

Decode j=E+(q+1)L by splitting the first (q+1)N integers into N
successive blocks of q+1 terms. Induct on N using sum_range_add.
For E<q+1 the remainder and quotient are E and L. In each block,
lastWeight is zero unless k+x+L+E≤q. Thus when k+x>q return zero.
Otherwise keep only L=0,…,q−k−x and E=0,…,q−k−x−L. Extend the two
ranges back in reverse order with zeros to prove equality. Use
Pool.shifted at b=7 for the remaining incoming digits, equal by
shifted_eq. Keep the 4096 and 23120 powers outside the coefficient
read. Zero entries can skip the entire selected price. This extends
to arbitrary final callbacks since the discarded multiplier is zero.

[SourceEntryTriangle2752](../../src/SourceEntryTriangle2752.lean) proves entryScan_eq for an arbitrary callback. At q=28 on four synthetic windows (k=2,7,12,17 and x=3, y=z=2 with tags 1,2,3), a callback cancelling the denominator powers gave the expected mass in 90.3 ms versus 367 ms for the square. Both standalone kernel checks used no axioms.

[SourceScanCertificate2752](../../src/SourceScanCertificate2752.lean) connects entryScan to the full Boolean scanCertificate, equivalent to selectedCertificate. The reduction of scanCertificate remains open.

### One shifted digit for the two mask ranks

Let f and g be the two mask codes for v=true and false, respectively.
Each is evaluation of a polynomial over naturals. For E+L≤5 use
directCode_bits and packedWhole with weights whole, otherwise
freeAtEq and natTotal sum these polynomials over all destination masks.
No range hypothesis on s is needed. For any such f=P evaluated at
a natural, digitAt f s is coeff(P,s) by packed_digit with radix
f(1)+1. The sum of the two digits is therefore coeff(P+Q,s).
Take b=1+log2(f(1)+g(1)). By the same lemma, read b s of
f(2^b)+g(2^b) is this sum. The outside multiplier and support test
in maskWeight are unchanged. This permits a single power-of-two
radix and a single shift even when the two original radices differed.
The two separate calls to the rank code at this common base are
still needed.

### Cost of the combined rank digit

In a degree-28 test with 12 pairs and all 29 digits weighted by
2^s, the separate reads took 20.9, 20.1, 21.1 ms. The shifted
sum took 41.3, 53, 44.1 ms. Both matched evaluation at 2 without
axioms. Inputs were
f(X)=(7213+i+133017X)^13 (180311+32278X)^15 and
g(X)=(171403+18831X)^13 (116937+(44314+i)X)^15, 0≤i<12.
Keep the original reads over this shifted variant. A second option
uses digitAt of the pointwise sum directly. Its radix is
f(1)+g(1)+1, sufficient by the same packed_digit argument. It needs
neither log2 nor two divisions.

[SourceMaskSum2752](../../src/SourceMaskSum2752.lean) proves equality of one natural-radix digit and the two separate mask digits for every sector. The same degree-28 probe took 13.1, 13.4, 14.0 ms with this variant and used no axioms.

### Final certificate interface

Replace only the sum of two digit reads in maskWeight by one.
Function extensionality gives the old lastMask, lastRow, rowPlane,
twoCold and scanPrice in that order. The row Boolean still consists
of the direct comparison when q≥3 and the three protected width
comparisons when q≥6. Thus one all over finRange 28 is sufficient
for retain_of_numerators. To check independent intervals without
duplicating any rows or hardcoding a table, split that list at an
arbitrary offset n into take n and drop n. The original all is
true iff both resulting alls are true by take_append_drop and
all_append. Repeat on either side. The two minimal nonempty probes
are the direct comparison at index 2 and the width comparison at
index 5. They separately test arithmetic and are not a proof for
the remaining loads.

[SourceRankPrice2752](../../src/SourceRankPrice2752.lean) substitutes the single digit in both cold sums while preserving the full terminal price.

[SourceFinalCheck2752](../../src/SourceFinalCheck2752.lean) derives retain_final from one Boolean hypothesis and proves split_check for any interval boundary.

[SourceFinalDirect2752](../../src/SourceFinalDirect2752.lean) and [SourceFinalWalk2752](../../src/SourceFinalWalk2752.lean) test q=3 direct and q=6 widths with kernel reduction. Both are feasibility probes pending queue results.

Use Bool.and_eq_true by rewriting before projecting the two row
conditions in certificate_iff. The isolated type check gives an
equality of propositions. The two directions and numerical endpoints
are unchanged.
