# Strict service bounds for honest signing at 2,752 bytes

For [SignerLog.image](../../src/SignLogImage2752.lean) use §§8–10.
The older limits in §§1–7 supply comparison prefixes only at
owner and HT0. HT1 and HT2 keep their search limits. The log
changes selection, and all six signing callbacks have local
refusal exits. The relevant end point is redesign_run in
[PhysStages](../../src/Uniform2752PhysStages.lean).

Sections 1–7 give the nine local statements needed from the earlier service
argument. The conclusion for item 17 is a bound on giving up, averaged
over the current digest and the still fresh part of the outside table.
A separate conclusion bounds the price of a fresh owner search or
lower-tree search. Neither conclusion identifies the reads or costs of
a concrete image. The hypotheses needed for that identification appear
at the point of use.

The old names below refer to Uniform2754ChainServiceNewCharge.lean,
Uniform2754ChainServiceNewScan.lean, Uniform2754ChainServiceNewRequest.lean,
Uniform2754ChainServiceSaltMachineNewRows.lean,
Uniform2754ChainServiceNewDamaged.lean and Uniform2754ChainServiceNewFails.lean.
Use the [strict data](../../src/Uniform2752BridgeStrict.lean) and
[strict sheet](../../src/Uniform2752StrictSheet.lean) throughout.
In particular the owner target sum is 435, its carry range has size
54,398, and its accepted count is the **screened** column of the
[census](../../src/Uniform2752ScreenCensus.lean).

## 1. Constants and the two uses of a row

Index the owner by l=0 and HT0 through HT2 by l=1,2,3.
Put K=⌊2²⁴/131⌋, T=2¹⁴⁴, X=NX(l), A=strict.NS(l),
x=KA/T, y=KX/T, ρ=(X−A)/X and R=2^(16/3744996). The following
table gives the offer count m, shortage allowance L, and integers
for the rate and moment bounds.

| l | m | L | B | Q | h | 10¹⁰ Sr |
|---:|---:|---|---:|---:|---:|---:|
| 0 | 722181 | 39/2³⁶ + 2⁻⁸⁰ | 19 | 3502 | 9039 | 11921100467 |
| 1 | 898520 | 2⁻³³ + 2⁻⁸⁶ | 23 | 20989 | 8241 | 11974504509 |
| 2 | 1090041 | 2⁻³⁸ + 2⁻⁸⁶ | 28 | 3424 | 8614 | 11976707271 |
| 3 | 1328199 | 2⁻⁴⁴ + 2⁻⁸⁶ | 34 | 21809 | 6735 | 11963683173 |

Write

    risk_l = (1−x)^m + ρ^14
    share_l = h/(10000 · 2^B)
    rate_l = 2^(−B) + (Q/10^7)^14.

The probability calculation can keep the smaller share. The
exponential price calculation uses rate_l in the sheet's failure term
and Sr_l as its offer multiplier. In detail,

    L_l + risk_l ≤ share_l < 2^(−B) < rate_l.                 (1)

[SearchRows](../../src/Uniform2752SearchRows.lean) proves
strict_eq, search_eq_stage, strict_bound and budgets. For the last,
we only need transitivity through the intermediate wide rate.
Alternatively checks_strict and tape_bound give the weaker endpoint
L_l + risk_l ≤ rate_l directly, by taking the fourth check before
relaxing the rate. The final pL endpoint of stage_strict alone would
not justify that step.

For prices, gates_strict gives 1−ZR(1−x)>0 and
ZR·x ≤ Sr_l(1−ZR(1−x)), where ZR=1+29613885/10¹³ ≥ R.
Thus the infinite geometric offer moment Rx/(1−R(1−x)) is at
most Sr_l. The expression increases in R on this interval by
cross multiplication. A stopped sequence of independent offers
with constant conditional hit probability x costs at most this
moment when each trial costs one unit and stopping only shortens
the sequence. Tree work before each offer needs a separate invoice.

## 2. Retains and the retry prefix

**Statement.** Let N=2²⁵, start with 26 slots, and take a ready state
with n+1 attempts remaining, n<N, and failed history h. The current
tape index is i=N−(n+1). Suppose selection with the current digest
chooses p and the guarded visit fails at stage t. On the same loaded
job let z be that visit with the original nonce, digest and p fixed.
If the new environment agrees on the tape below N−n and on

    L((p,t)::h) = base ∪ {seed} ∪ F(p,t) ∪ ⋃_{(q,d)∈h} F(q,d),

then z returns the same failure t with the same ordered list of calls,
including repetitions. Here F(p,t) contains every outside read in
the finite domain on that failed run. The selection, job data and
nonce must be functions of retained values. Message reads of the
visit must be at indices through i. Outside the domain the default
is common. For an explicitly supplied digest a, as in the old
Retains, the same implication holds whenever these read hypotheses
hold for the visit with a. For the loop one needs only the actual
digest, including the one restored after a repaint.

**Proof.** The seed agrees, so the two environments interpret the same
salt positions. Consecutive positions are distinct on the interval
since N≤2⁶⁴. The same injectivity argument works for a counter
encoded modulo 2⁹². Each visited message query has position below
N−n and each other query is protected or defaulted. Induct on the
oracle computation. A pure return has an empty list. At a query,
the head is the same, its replies are equal, and the remaining
agreement is on the original continuation's list. Apply induction
there and prepend the head. This proves result and list jointly,
hence equality of counts and any deterministic debit on that trace.

For a skip there is no new footprint. For a retry the enlarged set
contains the old one. Both successors protect the just-used tape
word. Earlier failure witnesses at pre-step fuel n+1 read tape
positions strictly below i, so installing the current answer does
not change them. A retry adds the present witness n and consumes
one slot. This proves successive readiness and stability of the
whole continuing decision. Only the locked set has to grow. During
a repaint at p one additionally keeps the complement of the full
visit region, which can vary with p.

**Lemmas and scope.** Use [eval_on_calls](../../src/Uniform2752AskedReads.lean)
with the extra list induction above, [Free.step_run and
eqFrame_run](../../src/Uniform2752RunFrame.lean), and
[resampling §§1, 4–6](Uniform2754WorkerThreeStationary.md).
If the read theorem requires a good key, include that event in
readiness and retain its base. A steady job with only
seed agreement could make an unprotected query and branch on it.
For instance, changing the reply to a single unprotected query
can change the failure stage, or just the length of a subsequent
branch returning the same stage. The old 2²⁶ bound on n supplies
no read theorem. To apply the result
one must establish the failed-run footprint, including every
examined upper merge and every failed prefix read, for the guarded
job.

## 3. NewRequest.average, NewRequest.estimate and searchBound

**NewRequest.average.** For each fixed legal owner carry and strict
request the uniform mean of the Boolean acceptance indicator is

    K · 3199870010607987969621066592200204 / T.

For each accepted rank the draw contains K distinct words with
that rank and carry. The carry intervals fit by K·X·CT<T and are
disjoint by quotient and remainder. The unused high 112 answer
bits multiply numerator and denominator by the same factor.
The strict set has the stated size by unranking and the screened
census. The raw offer similarly has mean y. In particular the
accepted event is contained in the raw event and the difference
has mass y−x=yρ. Use [SRequest.mean](../../src/Uniform2752StrictGate.lean),
[draw_rates](../../src/Uniform2752Search.lean) and the two
[draw equivalences](../../src/Uniform2752DrawJudge.lean).
The carry must be fixed before this draw. The old owner numerator
gives the wrong average.

**NewRequest.estimate.** For w in {16,32,64},

    Shortage.bill(w) + risk_0 ≤ share_0 ≤ rate_0.

Indeed Offer.uniform bounds the bill by 39/2³⁶. Apply (1).
The larger allowance L₀ also accommodates one separate 2⁻⁸⁰
collision term when that is needed. Count such a term only once.
The rate endpoint is already [failure_s](../../src/Uniform2752StrictGate.lean).

**searchBound.** In row l take a finite uniform sample decomposed
as a prefix and a fresh draw table. A prefix fixes a list of m
distinct draw addresses and a legal scanning rule. Initialization
may also inspect the complementary addresses. Assume the unavailable
event has mass at most L_l and that on available inputs failure
implies exhaustion of the scan with 14 refusal slots. Then

    Pr[failed] ≤ L_l + risk_l ≤ share_l ≤ rate_l.

On a fixed prefix, separate the chosen addresses from the rest by
the product bijection. Equal fibres give independent uniform replies
in list order. For a fixed carry the chance of no accepted draw in
m offers is (1−x)^m. If at least 14 raw hits occur, condition on
their positions in the full list. The first 14 raw hits are all
rejected with conditional probability ρ^14. If there are fewer,
this second event is empty. One may pad an early stop with the
unread suffix. Exhaustion is covered by the union of the two events.

For a carry chosen from prior replies, the three conditional
probabilities of no raw hit, a rejected hit and acceptance are
1−y, y−x and x at every step. Thus by induction their finite
sequence has the same law as in the fixed-carry proof. For a
policy admitting additional successes use the strict exhaustion
cover in [CarryPath](../../src/Uniform2752CarryPath.lean).
A short prefix may use an arbitrary distinct padding list if it
will be charged outright. When shortage itself uses draw replies
one must have a total scan cover on the same sample, then add
its unconditional probability to the shortage probability.
Conditioning on successful supply could bias the draws.

The main lemmas are [signer_probability and combined](../../src/Uniform2752CarryTable.lean),
[Row.le](../../src/FreshRetryRows.lean) and
[Cover.loss_le](../../src/Uniform2752JoinTails.lean).
[Local rows §§2–5](Uniform2754WorkerThreeLocalRows.md) describe
the required event covers and the independent arrays.

## 4. ownerWeighted and ownerTransfer

Let S=2⁶⁴. In the following table J is the integer root invoice.
The owner uses w owners, the first-list trace and the possible
completion pass. The charge here excludes the fixed overhead.

| w | J | fee | Completion cap |
|---:|---:|---:|---:|
| 16 | 24114323444666722027 | 31132 | 38074 |
| 32 | 24364064596815905731 | 34612 | 40666 |
| 64 | 25160402178881353484 | 45472 | 43130 |

**ownerWeighted.** Take a uniform owner tape with the residue
maps balanced at every width from zero through nine, the fixed owner shape and limits,
and acceptance mean x₀. Write G for Goodn and D for needed on the
tape. The weighted offered term is E[1_G R^D]. Then

    E[1_G R^D] + Shortage.bill(w) R^847545 ≤ Sr₀ R^fee(w).

[OwnerTables](../../src/Uniform2752OwnerTables.lean) gives B_eq,
root4 through root6 and fee4 through fee6. The accepted count in
the root check is KA₀. Apply Weighted.offered_rt with the two
child certificates and the root's balanced projection. It bounds
the first term by the checked root bill, including the rounding
allowance of one unit in the numerator. The extra exponent fits
because 16·847545 ≤ 4·3744996. Therefore the second term is at
most 16·39/2³⁶ ≤ 2⁻²⁴. The two allowances together cost at most
(2⁴⁰+1)/S, and the fee check gives

    (J+2⁴⁰+1)/S ≤ Sr₀ · pwL(za,16,fee)/S ≤ Sr₀ R^fee,

where za=18446798701602677371 ≤ S·R.
The last inequality follows by downward rounding in the power.
This is [finish_ext and ownerPriceExt](../../src/Uniform2752OwnerGateExt.lean).
The original first-list exponent 722181+cost(search w) is a
corollary by monotonicity. Using that smaller exponent to pay for
a completion after a short list would reverse the inequality.

**ownerTransfer.** On any joint finite probability space let the
tape have the uniform marginal. Suppose W≤847545 always and a
bad event E has probability at most Shortage.bill(w). Off E,
assume G and W≤D. Then E[R^W]≤Sr₀ R^fee(w). Indeed pointwise

    R^W ≤ 1_G R^D + 1_E R^847545.

Average the first term by the tape marginal and the second by
the loss bound, then apply ownerWeighted. Dependence between
the bad event and tape is allowed. This is transfer_ext in the
same file. For extended physical work take W=v.work+second.
[OwnerStage.work_max](../../src/Uniform2752OwnerStage.lean)
uses the three completion caps above. For the other inputs use
[Coupling.moment](../../src/Uniform2752OwnerCoupling.lean),
[Coupling.ofSecond](../../src/Uniform2752OwnerSecond.lean)
and the [expanded tape construction](FSOwnerCoupling2752.md).
The good-tape work comparison and physical accounting are required
at this application. The owner model's fixed overhead is
cost(fixed w)+96+1, separate from W. A continuation depending
on later draws needs its conditional bound for each owner input,
as in [stage_avg](../../src/Uniform2752OwnerAverage.lean).

## 5. SaltMachineNewRows.safety

The lower tree i uses layer l=i+1. S and za are as above.
The table uses the checked roots
[HT0](../../src/Uniform2752LowTables0Root.lean),
[HT1](../../src/Uniform2752LowTables1Root.lean) and
[HT2](../../src/Uniform2752LowTables2Root.lean).
The fee column belongs to these roots. Using the smaller low fees
from PriceTables with these invoices would miss the root checks.

| i | Modulus | J | fee | hard | hard+m+1 |
|---:|---:|---:|---:|---:|---:|
| 0 | 124 | 25337174523490952110 | 46327 | 186716 | 1085237 |
| 1 | 78 | 25830405680272032216 | 52775 | 203040 | 1293082 |
| 2 | 90 | 25389238238749050214 | 47325 | 202128 | 1530328 |

**Statement.** Put b=1+2⁻⁹⁴. For 0≤g≤1023 and any nonnegative
missed allowance M≤2L_l,

    b^g J/S + 160 M ≤ Sr_l R^fee.                           (2)

Here g counts groups and M bounds the probability of not paying
the early receipt. For the former two-shortage formula one can use
M=2c·2^(−e)+g·2⁻⁹⁶ with c≤255 charged joins and e=41,46,52
respectively. Indeed 255/2^e ≤ 2^(−(e−8)) and g/2⁹⁶≤2⁻⁸⁶.
If using actual incomplete residue blocks, charge each shortage
with its remainder by [Cover.priced_le](../../src/Uniform2752JoinTails.lean)
and the collision event by [tree_low_sites](../../src/Uniform2752LowClashLink.lean).
Two such covers still fit 2L_l. The two shortage terms here are
for the price proof. The failure proof in §3 needs **one** loss
allowance for its own cover.

**Proof.** The [shape counts](../../src/Uniform2752LowClashCounts.lean)
give g≤1023 and c≤255, including the root. For u≥0 and n·u<1,
(1+u)^n≤1/(1−n·u) by induction, multiplying the next factor by
1−(n+1)u. Thus b^1023≤1+2⁻⁸⁰. The earlier argument capped at
991 groups need not be assumed. Since J/S≤160,

    (b^g−1) J/S + 160 M ≤ 160(2⁻⁸⁰+2L_l) ≤ 2⁻²⁴.

The worst case is l=1. Each root's fee inequality now gives (2)
by the same downward-power calculation as in §4.

**Use with work.** Let H be the early receipt event. Assume the
real run on H has work at most the receipt's stage and the
unconditional paid part E[1_H R^stage] is at most b^g J/S.
Off H allow any work through hard+m+1. The former 1506183 upper
bound is too small for the last row, but 16·1530328≤7·3744996,
so R^work≤128≤160 there. If Pr[¬H]≤M, splitting the expectation
and using (2) proves the desired moment. Added to the fixed tree
costs 570411, 917683 and 570411, the three rightmost caps give the
strict sheet's rows 9–11. Adding the fees instead gives rows 4–6.

The connection to a receipt requires the following facts.

* The root has hit numerator KA_l, and za≤S·R≤za+24.
  Apply [checkBill_ok](../../src/Uniform2754ChainServiceNewJoint.lean)
  to the root check with x=x_l and denominator 1−(1−x)R.
  Use monotone child tables and the decreasing survival probabilities
  P(s) of the ideal join, P(0)≤1 and the stated svF tail at each
  alternating pair of child counts. The sum of the successive cost
  increments weighted by P is the expected child cost by telescoping.
  Multiplication by the geometric offer factor then bounds the ideal
  paid moment by J/S.
* For a group of at most 21976 fresh independent words projected
  modulo m′≤512 from at least 119 uniform bits, the maximal fibre
  has relative size at most 1+m′/2¹¹⁹≤1+2⁻¹¹⁰. Hence the expectation
  of any nonnegative function of the residues increases by at most
  (1+2⁻¹¹⁰)^21976≤b. Condition successively on previous groups.
  Distinct fresh indices must be justified before each projection.
  The argument does not assert uniform residues at odd moduli.
* Establish that the physical work on H is covered by this ideal
  receipt and that the unpaid set has the indicated covers. For
  example, charge failure of cleanliness and then failure of payment
  on clean lists. Take the union bound, without conditioning the
  residue law on being clean. A root inequality alone cannot supply
  a missing physical comparison or a missing survival bound.

## 6. damage_mean and NewFails.comparison

**damage_mean.** Fix the selected place and all previously exposed
values that determine the three legal carries. On fresh inputs let
D be the sum of the indicators of the three lower-tree faults.
If each marginal has the row law of §3, then

    E[D] ≤ share₁ + share₂ + share₃ ≤ rate₁ + rate₂ + rate₃.

For the product presentation integrate out the unused coordinates
in each summand. More generally, if the carry is chosen from earlier
draws, apply §3 conditionally before revealing the row and average.
A row that would never be reached may be filled in on a fresh
auxiliary tape, or its indicator may be zero. Linearity suffices.
No multiplication of the three success probabilities occurs.
For a physical application the fault at the first failed lower
stage must imply the corresponding covering event. This comparison
and the owner cover are the hypotheses of
[FreshRetry.Visit.le](../../src/FreshRetryRows.lean).

**NewFails.comparison.** The strict rates obey

    Σ_l rate_l = Σ_l (2^(−B_l) + (Q_l/10^7)^14)
               < 2⁻¹⁸ < 1/200000.

For example Q_l/10⁷<1/400, and the four extra powers together
are below 4/400¹⁴. The last fraction was the old Plan.fraction.
For item 17 retain the sharper value

    Σ_l share_l = 313625551 / 171798691840000.

At a fixed fresh selection, the indicator of visit failure is at
most the owner failure indicator plus D, by the first failed stage.
This yields the sum of the four shares on averaging. It does not
bound retry at a fixed outside hash. When the suffix was used,
allow failure with probability one.

## 7. From the local estimates to RetryH

At a ready history with j≤25 previous failures, install a fresh
digest and repaint the allowed outside coordinates for its selection.
For each fixed digest those coordinates depend only on the fixed
history and digest. Splitting the table into kept and redrawn
coordinates preserves the product mean. Integrate over the installed
word, whose position is outside the earlier tape. With the digest
bounds in [Retry §1](Uniform2754WorkerThreeRetry.md) and
[FreshRetry.average_le](../../src/FreshRetry2752.lean),

    Pr[retry] ≤ (1320465/10¹¹) Σ_l share_l + j·683/10¹⁶
              ≤ 25814/10¹⁵ ≤ 10⁻¹⁰.

Here a fresh visit bound must hold after fixing the digest and
the retained observations. A marginal bound over histories cannot
be substituted. The selection cap multiplies the fresh share, and
each old suffix contributes at most its own digest mass by a union
bound.

At j=0 the upper bound is 24106/10¹⁵. The corresponding non-skip
lower bounds are 13204647/10¹² at j=0 and 123456/10¹⁰ otherwise,
both at least 1/120000. These use the selection and used-suffix
counts, which are separate inputs to this argument.

For a nonnegative prefix weight W invariant under the permitted
refreshes on its support, apply preservation of mean to W times
the complement of each indicator. Contributions from outside
the support are nonnegative. Subtract from E[W] to get weighted
skip and retry bounds s E[W] and r E[W], with s=1−1/120000 and
r=10⁻¹⁰. This is [Access.resample](../../src/RetryPrefix2752.lean).
Restrict W to each whole continuing decision, successor history
included. Section 2 makes the restriction a valid prefix at the
successor. Induct on the counters. Exhaustion costs one when
either counter is zero, issue costs zero, and the two remaining
terms give

    H(n+1,k+1) = s H(n,k+1) + r H(n,k).

Thus Access.limitBy and [RetryH.tail](../../src/Uniform2752RetryH.lean)
give E[W · exhausted]≤E[W]·2⁻³⁹⁵ at (2²⁵,26).
For W the good-key indicator this prices the joint event only.
The key failure term, the machine simulation and the conditional
continuation prices for total cost remain separate obligations.
No conclusion here requires a retry cap uniform over fixed tables.

## Arithmetic check

Run `python3 -I -B docs/reduction/scripts/retry_service_2752.py`.
The [script](scripts/retry_service_2752.py) reads the census, root
bills and sheet exponents. For a nonnegative power it rounds the
base and each product outwards on a 2⁻¹⁹² grid. Monotonicity proves
the bounds by induction on the binary exponent. It checks the two
sides of the R interval by raising to 3744996, all six invoices,
the bias and missed allowances, the four shares and the 26 retry
ceilings. The lower bounds on remaining share in units of 10⁻¹⁸
are 76962290, 5282258, 206793 and 799 in layer order.

## 8. What has to survive a failed visit

There are two different coverage questions. In
[ImageLiveInstance](../../src/Uniform2752ImageLiveInstance.lean)
membership in footQ follows from the run itself. This is enough
for replay on footQ. To average a *subsequent* visit one also
needs an upper bound on what was locked. In the older
Uniform2754ChainServiceNewPaid.lean, retained uses runSame on
the older runner. [Failure scope §2](Uniform2754WorkerThreeFailureScope.md)
uses witnesses from signs which eventually succeed. Here we need
every completed retry, even in a sign with no later success.

### A lock for SignerLog.image

Use the limits, relocated arrays and local exits of
[Longer searches](FSOwnerRedesign2752.md). Apply
[SignLogTransport](../../src/SignLogTransport2752.lean) only
on Clear windows, below word 7964 and outside changed.
The 54 changed words and 42 appended words need their own
semantics. In particular the assembled limits replace the
original generator constants. Use the unbounded-by-time visit (still subject to all search
counters), from a selected place through its first exit. Separate
external time truncation. Fix the loaded inputs and use the
packet definitions and initialization of
[Signer visit](Uniform2754WorkerThreeSignerVisit.md),
[Upper inputs](Uniform2754WorkerThreeUpperInputs.md) and
[Lower inputs](Uniform2754WorkerThreeLowerInputs.md). For the
mathematical oracle program, take the digest and nonce as arguments.
Keep the tag-3 query in the caller. Extend out-of-range or inconsistent
decoded inputs by a pure exit before any query. In particular this
convention cannot remove any selected input. For the full footprint
use typed packet constructors on *every* continuation, including
ones which could not arise with a consistent table.

Use physical packet coordinates. Include in G the coefficient
installation, key event and fixed HT3 cells, group and chain
headers at all relevant addresses, and the deeper ring rows
(through row 2 inclusive). Include the secret-derived starts if
queried. These are whole classes, independent of how far a search
goes. Hold the seed separately. The deeper cells determine the
bases. If using normalized coordinates, apply the blockwise
permutation of [Changing the base §2](Uniform2754WorkerThreeRebase.md)
at this fixed exterior. No unknown base has to be recovered from
a selected opening. By [Failure scope §3](Uniform2754WorkerThreeFailureScope.md)
and [Physical menu §2.1](Uniform2754WorkerThreePhysicalMenu.md)
the following blocks are disjoint from G and each other at
distinct row/address pairs. Include every legal operand and
nonce, independent of acceptance or caching.

| Block | Address | Contents |
|---|---|---|
| J₃ | d | HT2 tips and joins, layer 3 draws |
| J₂ | c+512d | HT1 tips and joins, layer 2 draws |
| J₁ | b+1024(c+512d) | HT0 tips and joins, layer 1 draws |
| J₀ | p=a+512(b+1024(c+512d)) | both bottom ring rows, owner tips and joins, layer 0 draws |

At p let F(p,t) be G and the union of the addressed Jᵢ for
3≥i≥t, with t=3,2,1,0 in visit order. Keep first and owner
distinct. The former locks through J₁ and the latter through
J₀. In the block presentation of [Signer rows](SignerRowsCover2752.md)
one may move fixed auxiliary calls from G to the relevant
addressed region if the region is locked at every reached
record there. For the fresh law first expose these auxiliary
cells at the current address, then average the search conditional
on them. Use the tape prefix of §2 when advancing the digest.
A fixed digest in the block presentation does not justify
revealing later digest answers.

**Coverage proof.** Begin at path(3). It reads retained data.
At launch i>0 the shift drops exactly the lower digits of p
for the tree number. Leaf setup uses G. Appending a tip consumes
one or both calls at this tree, and appending a nonroot match
uses its own node at this tree. A comparison, pointer reuse,
suspension or restart changes no address field. A root match
issues the two ordered children at draw layer i with that same
address. This proves the claim by induction over the next
append or callback, including a losing comparison, a rejected
offer, completion and filtering. A zero exits before path or
reveal. A one allows both, using the selected arrays and marks,
then starts the next row. Thus the induction only advances to
the next block after success. For the owner, the fixed deeper
rows use G. A cache miss issues quarter or half requests down
to degree zero in J₀, a hit follows an initialized pointer, and
the owner pair, joins and offers stay in J₀. The reset of the
active flags prevents a hit from importing an old pointer.
Opening, reveal and packing use retained data. Restoring the
digest packet, marking the history and debiting a slot issue no
new query. This exhausts the calls up to either exit, using
[the signer](../../generators/sign_image_2752.py) for the
unchanged routines and [Image §§1–3](FSOwnerImage2752.md)
for the replacements. The argument
does not inspect a subsequent visit or require full first lists.

In particular the typed visit has no tag-3 packet even on an
arbitrary branch, giving the window condition. If the digest
read is included, the sole possible index is i of §2. The same
separation gives key_sep for a key event using only G. Apply §2
with these sets on matched live entries. Scratch bytes need not
agree if each is written before use. The initialization and
live-memory facts are obligations of the image refinement. One
cannot infer a whole-footprint theorem for an unspecified
OracleComp merely from runs on consistent hashes.

### Which locked rows can matter again?

Use [SignLogHistory](../../src/SignLogHistory2752.lean) and
[SignLogAppend](../../src/SignLogAppend2752.lean). The bitmap
tests exclude a third failure at d and a second at (c,d).
The log tests exclude a first failure at (b,c,d) and an owner
failure at p, using respectively 2(p >> 9) and 2p+1. They
cannot alias by parity. These tests use the occupied prefix.
A hit advances the scan but adds no record. A local miss
updates exactly its own exclusion and enters retry. The
[changed jumps](../../src/SignLogSites2752.lean) and log
operations have no oracle read. On refusal 14 the judge
returns four but the changed tree exits with zero, before
the caller can take its reject-on-four branch. This zero is
included even if the last offer credit was just debited.

For a selectable p, a prior record sharing any reached row
must have passed it, since a failure there would exclude p.
Reaching that row also locked every higher block at the same
suffix. Hence locked rows form an initial segment in execution
order, always leaving at least the owner fresh. The possibilities
are no replay or a fresh tail through i=2,1,0 with k>i replayed,
as in [fresh_unshared, shared_tail and shared_upper](../../src/SignRows2752.lean).
At each such row the higher path at
the same suffix fixes the incoming carry. Changing the marked
lower leaf only changes which marks are saved. By the comparison
induction of [Upper inputs §6](Uniform2754WorkerThreeUpperInputs.md)
the initialized cursors, comparisons, saved counters and callbacks
give the same selected pair, even across a restart. For this
application all replies used by that induction agree by coverage.
Only the carry for the *next* row may change with its chosen leaf.
Hence a completed replay contributes zero to the failure indicator.
Truncation supplies no retry witness.

Now expose the unlocked rows in order. Conditional on the
earlier blocks and the digest, whether a row is reached and
its incoming carry are fixed. Integrate its first-failure
indicator on its fresh block, and use zero if unreached
or replayed. Use §3 at HT2 and HT1 and §10 below at HT0 and
owner. Sum for a failure bound, or retain the ordered stage
prices to compose work. In particular an owner failure at a
different a can share all three upper searches. Only the
exact position is excluded by that record. The old selector
and the estimate in §7 alone do not price this shared visit.

## 9. From a physical search to a fresh receipt

The comparison is local to a reached fresh search. Condition
as in §8, before exposing its block. Count ordinary hash calls,
separating fixed setup from variable work. External interruption
can only shorten a simulated episode. Use the entry, storage
and counter invariants of the signer notes. This comparison
does not prove those instruction-level invariants.

**Owner comparison prefix.** [Owner coupling §§2–5](FSOwnerCoupling2752.md) already
gives the needed joint law at the installed limits. Its first
component supplies the tape for §4. Take E to be flawed. On its
complement each demanded quarter or half cache record costs eight
calls on first use and none on reuse, ordinary appends cost one,
and the root debit is one per offer. The cursor proof there gives
second=0 and W≤ideal.work≤needed, including a refusal stop.
[Owner count](FSOwnerCount2752.md) supplies the unconditional
cap with completion. Thus §4 applies even though the owner
carry was read from an earlier path. No independent draw of
that carry is required.

**HT first lists.** The older Uniform2754ChainServiceSaltMachineNewRows.lean
uses cover, with realCost from Uniform2754ChainServiceSaltMachineNewPaid.lean.
For the original comparison bands use this construction. Let H
be completion of the *virtual* first lists without shortage or
a repeated retained label within a list. Couple to independent
raw replies in the order of [Local rows §§2–3](Uniform2754WorkerThreeLocalRows.md).
At a double tip the second address still has the nonce. At a
join distinct ordered index pairs have distinct packets up to
the first repeat in a child. Different sites use separate
headers. Thus each next cell up to the first obstruction is
fresh. Fill unused independent slots even after stopping, and
complete the physical table independently on unread cells.
This gives both marginals by induction on the exposed prefix.
By the repeat and shortage counts there, Pr[¬H]≤L_l, so even
one cover suffices in (2). On H all m root draw addresses are
distinct and outside the lists. Assign a separate independent
draw array there. On the failed coupling branch dummy draw
slots suffice. No post-stop independence of physical calls
is used.

For a join v with child cap n let Cᵥ(s) count matches among
the first ⌈s/2⌉ left and ⌊s/2⌋ right entries. Put

    Uᵥ(t) = min({s ∈ [0,2n] : Cᵥ(s) ≥ t} ∪ {2n}),
    Dᵥ(t) = s + D_left(⌈s/2⌉) + D_right(⌊s/2⌋),  s=Uᵥ(t),
    D_tip(t) = (wt−1)t,  wt=1,2,2 for HT0, HT1, HT2.

Use the same formulas on arbitrary independent arrays, including
ones with insufficient matches. They are nondecreasing in t.
On H the actual cumulative demand t at each join is supplied.
By [Local rows §4](Uniform2754WorkerThreeLocalRows.md) the
left read opens comparisons with previous right entries, then
the right read compares with all available left entries.
Suspension saves the unfinished comparison cursor. Thus, summed
over all resumes, the t-th output is delivered after exactly
Uᵥ(t) child reads. A second output from the same read does not
advance s. At t=0 no child runs. No further read occurs on
delivery of the last requested output, even at the last pair
of the square. Induct from the tips. Each child output costs
one append call already counted in s, plus its descendants'
work or the extra tip call. This gives D, with the root itself
issuing only callbacks. Off shortage and repeats no completion
is entered and x26 cannot undo an acceptance.

Let j be the first strict acceptance index capped at m, using
m also on no acceptance. A refusal stop only shortens the
physical prefix. Each callback costs one hash, and path and
reveal issue none. Consequently on H the variable debit is
at most j+D_root(j). Off H the two-list argument in
[Completion and cost](FSOwnerPrefix2752.md) applies with the
*installed* caps. Charge at most two full lists per nonroot
internal site, a single completed nonce list per tip, and m
draws across both phases since offer credit is never refilled.
[SignerTree](../../src/Uniform2752SignerTree.lean) gives 186716,
200064 and 198032 with single tips. Add 0, 992·3 and 512·8 for
the extra calls. This yields precisely the hard column of §5
and even leaves its extra unit unused.

### Averaging the receipt

Drop the H indicator on the independent arrays by nonnegativity.
The receipt now uses only the residues for matching and the
independent acceptance trials. No demand depends on the numerical
value of the label returned by that demand except through the
parent's comparisons. Charge each pair of child lists as one
group. Each slot enters one group only. The match uses the low
120 bits modulo the parent modulus, with modulus one at a
double tip. Apply the §5 projection bound to the complete arrays
using [the widths](../../src/Uniform2752LowClashCounts.lean).
This costs at most b^g. In particular the projection is made
before restricting to any stopped scan.

Under uniform residues, for fixed demand t the parent scan
depends only on its own group. Conditional on s, the child
groups below it are independent with their original laws.
Thus the expectation of R^D is bounded recursively by
[Salt.step and Levels](../../src/Uniform2752SaltQuote.lean),
starting with the displayed tip formula. Indeed U is reach
since U(t)>s iff C(s)<t for s<2n. This also proves the
recursion on arrays that would be short. Use
[Cert.sound](../../src/Uniform2752ChildRepairTree.lean) and the
shape equalities for the two actual children. At the root
this bounds the conditional moment for s reads by

    f(s) = R^s (A[⌈s/2⌉]/S) (D[⌊s/2⌋]/S),

where A,D are the monotone child tables. This bound is
nondecreasing through 2n.

Extend the trials to the first strict hit T without capping,
independently of the lists. Increasing j to T increases the
majorant, using saturated U even for T>m. Put q=(1−x)R<1
and η=1−q. Weighting Pr[T=t] by R^t gives Rx/η times the
geometric law η q^(t−1) on positive t. For this latter law
the survival probability through s<2n reads is

    P(s) = E[q^C_root(s)].

Set P(s)=0 for s≥2n. It decreases weakly, starts
at one, and is bounded for positive right count by
[sv_le](../../src/Alias29PortGeo.lean) with y=η and the root
modulus for s<2n, and trivially thereafter.
Indeed the two prefixes are independent uniform residue
vectors. Expanding f(U) as f(0) plus its successive increments
up to U gives

    (Rx/η) (f(0) + Σ_{s<2n} P(s) (f(s+1)−f(s))).

This is exactly the left side of checkBill_ok in §5. Hence the
paid part costs at most b^g J/S, as required.

**Scope of the comparison.** Replayed successful upper searches may cost their
full debit at a fixed history. Use the deterministic cap there.
The conditional estimates here price fresh episodes, including
the work before a miss. They supply no change of execution order
or unconditional whole-sign moment. [Owner order §5](FSOwnerOrder2752.md)
gives the obstruction for the installed order, and
[the physical map](FSOwnerPhysicalMap2752.md) treats a proposal
with different limits and routing.

## 10. Physical prices on SignerLog.image

Here are the witnesses for the interface in
[PhysStages](../../src/Uniform2752PhysStages.lean), at a reached
fresh block with the higher blocks fixed. Use the entry and
frame assumptions in [Signer rows](SignerRowsCover2752.md),
including the enlarged storage bounds. Count calls in the
uninterrupted computation for the stage law. A time cutoff
may use a prefix of this cost but cannot supply a miss.

### Owner and HT0

Use [Prefix projection](FSOwnerPrefix2752.md) and
[the changed joins](FSOwnerRedesign2752.md). Write O,N for
Oold and Nnew, h for hrate and q for qr. All four constants
are indexed by the row. The limits and debit ceilings are

| Search | O | N | Maximum stage calls | cap in PrefixFacts |
|---|---:|---:|---:|---|
| Owner 16 | 722181 | 1150000 | 2039176 | ownerCap w |
| Owner 32 | 722181 | 1150000 | 2061967 | ownerCap w |
| Owner 64 | 722181 | 1150000 | 2096726 | ownerCap w |
| HT0 | 898520 | 1100000 | 1862763 | 1870411 |

The owner bound here uses the enlarged cache and both list
allocations, with fixed cost and 97. For HT0 it uses
570411+192352+1100000. A log append and a local refusal exit
have no additional HASH. These caps replace the old hard
charges, including when the new search goes to completion.

**Product.** Split the actual block B by packet class into
Λ (all nondraw cells) and Δ (the whole draw table). Restriction
and disjoint pasting are inverse. Auxiliary factors ignored by
the stage may go into Λ. Condition first on any auxiliary
inputs needed to fix the lists. The following detail ensures
that bad and G really are predicates of Λ, even when a first
list is short. No extension of the sample space in PrefixFacts
is necessary.

Order list slots bottom up, and at each site in output order.
First allocate the old slots at *all* sites, then the added
slots in bottom-up order. For a tip with two calls allocate both.
Read whole physical nondraw replies at the addresses specified
by the generated lower records. Stop assigning real addresses
on the first repeat or inability to supply the required slot.
Check the old root count before the enlarged tests. At a stop
fill all remaining slots in a fixed order from unused nondraw
cells. There are enough cells: even one nonroot binary join
header allows two independent 119-bit operands, far more
addresses than the total slot count (bounded by the stage
caps). Use the whole legal operand domain, including packets
not issued. Reserve the auxiliary cells separately.

At each step the next index is a deterministic function of
the already read values and has not occurred before. For real
assignments this follows from §9 and the degree and nonce
separation of the owner menu. For padding it holds by choice.
Append all unconsumed cells in canonical order. This map is
invertible by replaying the rule to scatter the answers.
Consequently the complete slots have product law. In the
second part of the allocation continue each node after its
old prefix. A fresh match may still be in the last old strip.
The complete old square comes first, so enlarging child
lists never changes an already assigned match. Thus a stop
during extension preserves the old assignment.

**List predicates.** On these slots let bad be any old
shortage or any enlarged within-list repeat. Let G be failure
of any changed join's enlarged count test, evaluated on full
slots including padding. A stop for a repeat is in bad. An
old supply stop is detected by its old child slots. A new
supply stop off bad is detected at the changed join whose
full children were just tested. Therefore off bad the first O
offers have their physical operands, and off both events all N
do. By the product law the bounds from Prefix projection give

    Pr[bad] ≤ L i,       Pr[G] ≤ 1/8192,

with L as in [PhysPrefix](../../src/Uniform2752PhysPrefix.lean).
Use the larger repeat counts even for the old-prefix test.

**Common draw list.** Set n'=O and n=O on G, n=N otherwise.
Off bad use the n distinct physical first-pass draw indices.
The first O are precisely the projected ones. On bad take
refuse false and ok' false. Else define refuse by at least
fourteen raw hits among these n draws with their first fourteen
all refused, continuing virtually after a stop. This single
event contains either prefix's refusal stop there. Conditional
on Λ these draw indices are fixed and distinct. Hence §3
gives Pr[refuse]≤q^14 and the conditional no-acceptance bounds
(1−h)^n and (1−h)^O. In particular the extra G term is at
most Pr[G](1−h)^O, even if G depends on every old list.
A later refusal after the guaranteed prefix needs no extension
of refuse since reaching it already required no issue on the
guaranteed prefix or an earlier refusal stop.

**Success comparison.** Off bad set ok' true exactly for
strict selection through O before a local refusal stop. Give
that event the old first-pass debit d', including the actual
fixed calls. Put d'=0 elsewhere. This is a restricted success
indicator, so no comparison of completed second passes is
required. On ok' the cursor induction in §9 and the old-square
prefix show actual success with exactly d' calls. In particular
take actual counts on both sides of this equality, using
reserves only for inequalities. Changed offsets affect storage,
and neither the log nor the bound checks add a call here.
Off bad, failure of ok' outside refuse requires no strict
acceptance through O. Failure of the physical stage outside
refuse likewise requires none through n, since the flag cannot
veto an available repeat-free prefix. These are the two
conditional miss implications in PrefixFacts.

Finally the success contribution of d' is bounded by the
original owner or HT0 receipt on the projected arrays. Drop
the restriction against added repeats by nonnegativity,
keeping the original good-prefix condition. Its marginal is
unchanged by the adaptive permutation. Apply §9 and include
the fixed charge from the same row of the strict sheet. This
gives ownerS w or ht0S respectively. There is no conditioning
on success in this calculation. These choices supply all
fields of PrefixFacts. Now owner_of_facts and ht0_of_facts
charge the extra success term and the full failure term at
the new caps.

### HT1, HT2 and replay

For i=2,3 the same §9 receipt bounds the success contribution
by z_(3+i) Srᵢ after adding fixed setup. A local four ends no
later than the original stop. Include it in §3's failure
cover and pay each miss at z_(8+i), using 2210765 and
2100739 respectively. Thus for every X≥1 and u≥0, splitting
the expectation gives

    E[R^d (if ok then X else u)]
      ≤ z_(3+i) Srᵢ X + z_(8+i) rateᵢ u.

For a locked successful prefix §8 gives success and the
corresponding full cap, including 1870411 for HT0. This is
[replay_price](../../src/Uniform2752PhysVisit.lean). Combine
the fresh tail with that prefix by StageLaws or SharedLaws,
integrating the owner first and HT2 last. Charge 154 only on
issue. This order retains the true carry dependence.

The [prefix check](scripts/fs_owner_prefix.py) and
[independent recurrence check](scripts/fs_owner_redesign_check.py)
give the projected counts and the conditional moment
65505.498628232. The inequality still needs the image facts
at the changed sites and the matching ready-state simulation.
No conclusion here transports a run across a changed fetch.
