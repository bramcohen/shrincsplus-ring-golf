# Physical comparisons for the six large-load sums at 2,752 bytes

## 1. Statement

Use the ticket law and weights of [Large §1](Uniform2754WorkerThreeLarge.md).
Fix a live width and load (k,q), put u = 16·2^k, W = 2^20·10^6·weightW k q
and E_j = deepAt j k q. The inputs to [LargeSums §6](LargeSums2752.md)
are the following paper inequalities.

* For q ≥ 46, Pr[regular] ≤ R⁺(u,q) of [Sweep §5](Uniform2754WorkerThreeEarlySweep.md).
* For 29 ≤ q ≤ 45 and each range I = [0,26), [26,36),

      Σ_(j∈I) Pr[E_j] ≤ F_I + S_I.

  Here F_I is the positive First schedule sum in §3 with the middle
  increments where applicable and the extra exit boundary at (32,29).
  S_I is the corresponding spill in §4. Neither left side has a cap test.
* For the same 51 pairs and each j = 36,…,43, W Pr[E_j] is at most
  the sum of the nine integer ceilings of [DeepFinal §4](DeepFinal.md)
  at that pair and date.

For the external witnesses take, on **all** arguments,

    A k q a r = True,
    Rp k q = prob q (fun a r => Event.regular k a r).

On the actual product of q helper tickets and one target ticket,
every indicator of ¬A is zero. Its average is therefore zero and
Pr[E_j ∩ A] = Pr[E_j] for every j. The four empty exceptional sets
satisfy the cover and cardinality conditions of LargeSums §1.
The internal count test T in §3 can fail. Both sides of its
partition are paid below. Setting A to True in the conclusion of
[DeepLargeClosure §1](DeepLargeClosure.md) alone would leave out
the middle part of Tᶜ. Likewise Rp is the true probability and
R⁺ only its numerical upper bound.

All three comparisons already have paper arguments on main at
`7152fc5b8`. The following is a guide to their scope and the steps
needed to compose them. The older 2754 filenames below refer to
auxiliary arguments reused at the indicated parameters.

| Comparison | Where the argument is given | Scope |
|---|---|---|
| Regular to schedule, including last column | [DeepSweep §§2–5](DeepSweep.md), [Sites §§2–5](Uniform2754WorkerThreeEarlySites.md) | One test of regularity per draw |
| First witnesses and exits | [DeepFirstInterval §§2–5](DeepFirstInterval.md), [First §§2–8](Uniform2754WorkerThreeEarlyFirst.md) | Early dates on the permanent limits |
| Shorter windows and extra guard charges | [DeepMiddle §§1–3](DeepMiddle.md), [Large §3](Uniform2754WorkerThreeLarge.md) | Middle dates on those limits |
| Replacement and removal of limits | [DeepFull §§1–3](Uniform2754WorkerThreeDeepFull.md) | Both unrestricted sums |
| History to terminal and path prices | [DeepFinal §§1–4](DeepFinal.md), [Guard §§1–4](Uniform2754WorkerThreeGuard.md) | Individual loads, with two different stopping dates |
| Joint prefix and discarded weight | [DeepJointCensus §§2–5](DeepJointCensus.md), [PrefixFold §§3–5,7](Uniform2754WorkerThreePrefixFold.md) | Keep the center coordinate through the last transition |

## 2. Sweep

Take B = 2048. Use the product draw of DeepSweep §1. Retain at most
29 initial centers, 15 at four, 12 at the ten later block boundaries
and 14 arrivals per block. By DeepSweep §2 the cost of all omissions is

    C(q,30)/u^30 + C(q,16)/(16u)^16 + 10 C(q,13)/B^13 + 11 C(q,15)/1024^15.

On each retained regular draw record the actual center runs. A slot
unresolved by centers needs D, O or a joined outer child. In the
third case use the window bound of Sites §2 through slot 35 and
the complete tree thereafter. The positive slot polynomials of
DeepSweep §2 dominate one on these draws. Their product still does
so even if witnesses for different slots use the same label.
An ordered list of m arrivals represents the set m! times and costs
1/m! per ordering.

For a chosen product keep the last prescription on each label.
After separating off the basic part of its next position price,
a short-lag excess can come only from that last prescription. A
release has at most one successor. DeepSweep §§3–4 bound the sum
over such matchings by eliminating whole roots, applying (1) to
distinct outgoing tails **before** allowing their destinations to
choose donors independently. This prices repeated uses without
conditioning on absent visits. The word count in §5 keeps one
common target word per block. Invert intersections to exact
unresolved masks on counts before applying mask-dependent prices.

At 44 retain the offset restrictions on labels until the column
test. Besides zero the possible offsets are ±512, ±513 and ±1024.
The retained X lists at 44 avoid these positions and those at 45
avoid their children and the children of exits and O at 44. Hence
a turn prescribed to reach an X at 45 does not expose a tested
column. For h survivors, condition on the common target column
and use independent helper columns. At most four extra noncenter
witnesses suffice. Summing the ordered column and offset counts
of DeepSweep §5 and averaging the target once gives

    min(1, Σ_(b=0)^4 D(h,b) (P_G/B)^b / (1020^(1+h+b) b!)).

The alternative price one drops the whole test at fixed schedule
parameters. The offset sum is already in D. Combining this with
the exit partition below and adding the omissions once gives R⁺.
The first dates are disjoint subsets of regular, so no factor
counting dates enters this comparison.

## 3. First schedules and exit partition

For q = 29,…,45 replace the initial and date-four limits by 33
and 18. Call the resulting event T. It depends on the whole draw,
independently of the proposed first date. On E_j ∩ T, earlier
unresolved slots require D or O. At j apply the first-frame
orientation after testing owner support. Use the inclusion-minimal
large intervals preserving the occupied union at depth nine.
Every retained interval has a private cell.
Use the image bound for cells outside their union and subtract
four per absent endpoint as in DeepFirstInterval §2. This gives
a lower bound c on occupied small-list weight. After d
choices the remaining weight is at least c−8d. Dividing by that
quantity at each step gives total charge at least one by backward
induction for the lengths allowed in DeepFirstInterval §2. Keep
the complete triples separate.

Only the near endpoint can share a simultaneous requirement.
Its candidate intervals nest, so at most one was selected. For
its age z, the first one at position f among the next z+1 oriented
target bits gives a free slot j+f with weight 2^(-f). The slot
retains its rank mask. If there is no one, pay the helper bit once,
giving immediate exit or compulsory arrival with weight 2^(-z−2)
each. For each fixed choice the estimates hold uniformly in the
remaining target route. This justifies averaging each summand
without assuming a fair suffix conditional on witness selection.
The two-state recursion of DeepFirstInterval §5 sums the default
case and every single modification exactly once.

On dates 26,…,35 the shorter window still meets the small-list
thresholds by DeepMiddle §1. At the guard add the following to
**each** original flag's incoming numerator, once.

| 44−j | Triple | Other |
|---|---:|---:|
| 9 | 15 | 27 |
| 10 | 3 | 63 |
| 11,12 | 3 | 3 |
| 13,…,16 | 0 | 3 |
| 17,18 | 0 | 0 |

At nine, private cells and the endpoint discount give 15 and
⌈403/15⌉. At ten, after removing existing allowances the bounds
are 10−7 and ⌈22+26·31/15−13⌉. The later additions pay lag nine
after a compulsory exit at j+z+2. The lag-ten unit is already
included. A compulsory arrival uses the run law. DeepMiddle §2
proves these bounds for simultaneous heads. A first site acquired
at date 44 still pays its ordinary price.

For either schedule take the exit counts of blocks 0,…,8.
At width 16 subtract two from the block-zero count only.
Let M be the maximum of the resulting nine counts. The count is c+m+b−h for entering centers c, additional
arrivals m, compulsory starts b and survivors h. Sweep has b=0.
An immediate compulsory non-arrival is priced separately. The
last two blocks retain only permanent limits. Use endpoints

    1, 2, 3, 5, 8, 13, 20, L

with L=29 for Sweep and 33 for First. The first class includes
M=0. No arrivals occur in block zero and the later run bounds
are 15+14 and 18+14 respectively. Thus these classes exhaust the
retained draws. For First at (32,29) insert 4 in both date ranges.

To see why the insertion works, fix endpoint e. Write F_e(t)
for the sum of nonnegative history charges with M ≤ t, using
the e prices throughout. Restrict the physical cover to histories
with a < M ≤ e before relaxing any exclusions. The schedule keeps
all actual starts and survivors, hence the same restriction on
the counted histories gives an upper bound. Its value is

    F_e(e) − F_e(a),

with the second term zero in the first class. This is subtraction
of nested sums of the same summands. Round the first up and the
second down. The exit allowances e for ordinary lag ten and 3e
for the guard apply also at e=4 by DeepFull §2. Recompute the
dependent prices at four for (3,4] and use five for both terms
of (4,5]. The guard increments above do not depend on e. Summing
the First differences over branches and dates in I defines F_I.
Any saving from the split compares the old and new numerical
upper charges only.

## 4. Removing T

First dates are disjoint. The contribution outside T for range I is
Pr[Tᶜ ∩ ⋃_(j∈I) E_j]. For the early range use the entire union bound

    S_early = C(q,34)/u^34 + C(q,19)/(16u)^19
              + 10 C(q,13)/B^13 + 11 C(q,15)/1024^15.

For S_middle multiply only the third term by q/512. Indeed, fix the
target and 13 prescribed centers at one boundary s ≥ 8. At s=8,12
pay B^(-13) first. At turn 24 every middle event requires a center,
D or O, costing at most 3q/B given the prefixes through s. At s ≥ 16
use turn 5,4,3 at widths 16,32,64 respectively. D and O are then
out of support, so a center is necessary at cost at most q/512.
Given all prefixes to this turn, at least eleven fresh turns remain
for each prescribed label. This pays B^(-13) even when the earlier
center is one of those labels. The common necessary condition
serves the entire middle union. Summing over subsets and the ten
boundaries proves the replacement. This is the step from the
capped estimates to the trivial external cover in DeepFull.

## 5. From histories to the last eight dates

Put n=q and H=45−j. By DeepFinal §1 the bucket average of occurrence
cost already includes the unit cap. Thus after splitting into nine
physical pieces the history average carries W, with the unit cap
included once. Apply Guard §1 at the region inequality. For j<40
stop at 40 and order sizes 3,…,10 separately, keeping the remaining
piece. For j≥40 stop at 44 and bound the **sum** by sizes 3,…,n.
There is no componentwise assertion at this stop.

For each history keep its profile π=(a,high,mid) and center count c.
The reserve product R(v) enters the joint mass M(c,π) once. To bound
M restrict the tariff to this center count before taking the target
average. On a positive terminal frame the decoded center count is
the active count by Core.center and decoded_C. The restricted
terminal price therefore pays the original fee there and zero
suffices elsewhere. The frame step admits any nonnegative continuation,
so backwards induction followed by the forward edge inequality gives

    M(c,π) ≤ N(c,π) / 2^256

for the full joint numerator of DeepJointCensus §§2–4. Marginal
profile counts alone would not justify a price depending on c.

Use PrefixFold §5 on the same layers through date j. Write D_t
for discarded weight before reset, with state weight 1+4·pending.
Full entries dominate retained entries by monotonicity. On an edge
of multiplier α the difference of ceilings is at most α times
the input difference plus one. With its growth bound (G) and
weighted edge count C(n), start at Z_0=0 and take

    Z_(t+1) = 0                              if Z_t + D_t = 0,
              ⌈g_t (Z_t + D_t)⌉ + C(n)       otherwise.

This includes the last edge with g_j=1. Hence missing terminal
weight is at most E₀=Z_(j+1). The ranges in PrefixFold §7 include
these dates and loads. Each terminal key fixes both the center
count and the recent count. At a block boundary high is fixed and mid is
binary. Otherwise mid is zero and the high endpoints differ by at
most one. Thus for retained numerators Y the total positive part
of N−Y is at most 2E₀. For any 0 ≤ K(c,π) ≤ Kstar this proves

    Σ M K ≤ (Σ Y K + 2E₀ Kstar) / 2^256.

It remains to identify K. In the notation of DeepFinal §§2–4,
factor out the reserve and bound selections of degree d by e_d.
Only noncenters can be selected with positive weight. Reinsert
their nonselected factors because their normalized constants are
at least one. This yields e_d U / Q^(n+d) coefficientwise and
leaves even zero-constant center factors unchanged.

* At 44 the terminal table is the merged column count at scale
  1020^5. At 40 expand the last word on t additional lanes. For
  k initial lanes with k+t ≤ 8, invert masks at a common target
  word to the nonnegative rows of DeepFinal §3 before taking
  upper bounds. For larger counts the unscaled row mass is 6^t.
  There are at most k+t final centers and at most four remaining
  tests. The terminal polynomial is increasing in center count,
  so its maximum over the test count at k+t centers suffices.
  Applying the resulting table to U gives P_0 and P_1, where
  P_1 shifts the center index once for the carried boundary.
* Count paths by advancing the covered right endpoint, requiring
  the next interval to cover that endpoint and start past the
  preceding one. Endpoints increase strictly. Using all H levels
  includes each actual path with its last generation g unchanged.
  Sum the off and carried weights in DeepFinal §3 against d!
  times these counts. This gives A_d,C_d, including the zero
  off weight at j=39. All terms are nonnegative.

Consequently the ordinary degree price K in ticks is

    W e_d (A_d P_0 + C_d P_1) / (D Q^(n+d) B),

where B here is the terminal scale of DeepFinal §3. At stop 40
the remaining piece instead uses the exterior leaf bound and
twice the distinct-owner product, giving the additional price

    W min(1,2n/2^H) Σ_(d=11)^n 2 b(H,d) d! e_d / Q^d.

For each price take the dominating sorted rates of (n,3,1) for
e_d. For P_r replace old noncenters by recent ones at fixed c
and then maximize over c separately for each r. This gives Kstar
without any monotonicity assumption in c. Charge the loss on every
price used, including the separate remaining piece at 40. Group
by min(d,11) and round up once per label at this pair and date.
This gives exactly the nine-ceiling comparison in §1.

These are paper implications using the cited site witnesses, rank
counts, prefix transitions and terminal tables. In particular the
finite window argument uses the Cyclic.good witnesses identified
in DeepSweep §2. The arithmetic checks in LargeSums and the
independent closing transition in DeepJointCensus §6 do not
constitute Lean proofs of these physical inputs.
