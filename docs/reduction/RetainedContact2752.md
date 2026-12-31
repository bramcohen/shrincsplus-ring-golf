# From a prescribed contact history to the retained heavy rows

This is the paper supplier for `LargePort.heavy_of_retained`. The detailed new
step is the cap in `Tariff.covers_histories` of
[the W2 development](https://github.com/bramcohen/shrincsplus-ring-golf/tree/af03faba05a079265e086eca4058e761332cdea9/src).
Source names below omit `Uniform2752LargeFirst`. Use the definitions there,
including the structured positive menu. Treat the results cited from the
papers as mathematical lemmas and their finite arithmetic as exact integer
checks to port. This note is independent of whether the development builds.

Write B = 2048, modulus B+1, u = 16·2^k, q = i+1. Use W of
[Retained H1](RetainedH12752.md), including the load cap and the tick scale.
A tape consists of one of u owners and 45 fair bits. Dates are positions
before turning. The last bit is the extra bit of the column comparison
in §8. Rank words are independent across blocks and labels, uniform on
indices, with repeated digit strings counted once per index.

## 1. Fixing the summand

For First fix a live 29 ≤ q ≤ 45, slot j < 36, exit endpoint e, triple
indicator, admissible timeline t, initial label set S of the prescribed
size, ordered tuple δ of n nonzero guard offsets (0 ≤ n ≤ 4), target r,
and tag d = 0,…,6. Tag zero means no near endpoint. Otherwise its age
is d−1. Write w for the target path. The target rank indices are resampled
in this comparison. No other part of the target is resampled yet.

Use the following notation in block z, starting at s=4z.

* C, h are the incoming and outgoing counts, m the actual arrival count,
  f the incoming three-bit flag. Use the exact state and arrival fields
  of t. The meeting sets on helper tapes v are C_i = {l | v_l and w
  coincide at s+i}, i = 0,…,4. A fresh label is in C_{i+1} ∖ C_i
  for some i. Its turn is i.
* A change c is normal, free at one absolute turn, or forced at one
  absolute turn. Let b be 1 in the block containing a forced turn and
  zero otherwise. Put l = m−b. An infeasible choice contributes zero.
  Write p for the block ceiling of the A numerator at f, using the
  supported dates of this block. N is `Paths.radix z`.
* A history x has in each block a target index, C entering draws,
  l ordered pairs (supported turn, draw), and b forced draws.
  A draw is a rank index and four bits. An entering draw starts at
  local time 0. An arrival at i starts at i+1. Evaluate against w
  and the common target index as in `Rank.evaluate`. Write M for the
  resulting eleven exact miss sets. Keep the history only if the
  survivor counts are h, `Law.feasible` holds, j is missed, and
  f' = (2f + 1[there is a miss at j < t' ≤ 35 in this block]) mod 8.
  Even a free miss changes the flag. Let U be the missed turns except
  j and the free turn. The tariff at j is one. Put H_s = price(s)/2^88
  for ordinary turns, H[d] = front(d)/2^224, G = terminalRate(t).
  The letter H with square brackets always means a first-root coefficient.
* Set π_S = (u−1)^(q−|S|)/u^q. The following quantity, with zero on a
  rejected history, is exactly `shiftCost`. Here (a)_l denotes a falling
  factorial with natural subtraction, zero for l>a.

      Q(x) = π_S (G/B)^n ∏_{s∈U} H_s
             · ∏_z [(p−C)_l / ((2B)^l l! N^(1+C+m) 16^(C+m))].

  In a zero-arrival block the falling factor is one, even for p=0.
  For l>0 a realizable assignment has C+l≤q≤p. This also explains why
  no division by a possibly zero tariff or slot price is needed.

The required comparison at this fixed target is

    ageBill(d,r) ≤ H[d] · Σ_x Q(x)                              (1)

for d=0 with c normal, and for d>0 with the sum on the right averaged
over the two `withExit` choices of c. The sum on the left includes all
routes of the fixed branch and tag. Do not spend H[d] once per route.
This is the exact quantifier order of `covers_histories`.
It applies to every admissible timeline, including ones outside the
count caps of §9. Impose those caps only when restricting the event
for the numerical comparison. An empty physical fibre costs zero.

Expand `age_joint`, `jointWeight`, `rawMass`, `assigned`, `rawPrior`,
`routePrice` and `choices` by finite distributivity. A term consists of

1. the tapes, rank pool, exact initial set and counts, and the mask pass tests,
2. one enumerated large list, one ordered distinct small list and a
   joint injection of their markers into labels,
3. one pick at each paid missed turn, with a label on each distinct
   date/site of the union of their footprints,
4. an injection on the n prescribed guard offsets.

Keep all their positive tests. The coefficient besides the uniform
averages is the product of the small-list fractions and the menu
coefficients. Each positive small weight already implies an interior
site. A marker assignment witnesses occupancy, so deleting the additional
occupancy indicator on a selected marker changes no positive term.
`Enumerated` gives a unique sorted list per large set. Repeated
representations of a footprint by *different picks* are different terms
and will be paid separately. Within a term the footprint uses a site once.

For d>0 orient the target to the right of the first sibling. If the
first one in the d target bits after j is at position a, starting with
one, set c = free(j+a). Both exit choices give this c. Otherwise the
near marker is the other parent A at j+d. Read the assigned helper's
turn there. Its arriving value gives c = forced(j+d), naming that label
as compulsory. The other value gives c normal, with a separate release at
j+d+1. In these two alternatives put β=1/2, and put β=1 in every
other case. The helper bit is paid by β exactly once. No test at the
forced turn is erased. In particular `routeDates`, which uses the false
exit choice, is valid in both alternatives. At age d−1 the interval
of possible first coordinates meets the later intervals only at the near
boundary. The A,D,O and exterior-quarter formulas in
[First §3, Lemma 1a](Uniform2754WorkerThreeEarlyFirst.md#collisions-with-the-later-schedule)
show that the only shared ordinary requirement was the free turn.
If the near A is used, other arrivals there are distinct from the
marked label. No second label is charged to supply that first marker.

## 2. A mask-preserving transport

The following is a convenient strengthening of `encode_history`,
`tracks_count` and `named_pool`. It avoids two pitfalls in using the
unstrengthened statements. A tape coefficient can depend on the miss
mask. Also, matching all four direction bits of an entering helper
exposes bits after its exit. A future contact priced from the exit
requires a fresh suffix. Averaging just the bits before arrival would
leave this problem for an entering helper even when there are no arrivals.

For a draw starting at a∈{0,…,4}, let D be the first index at least a
where the draw direction differs from the target, with D=4 if absent.
Its read interval is [a,min(4,D+1)), of length L. This includes the
diverging bit. When a=4 the interval is empty. A label leaving at D
is released at date s+D+1. It cannot return within the block since its
displacement starts at ±1 and keeps its sign and magnitude between one
and 2^(v+1)−1 after v further turns. Thus each participating helper
appears in exactly one of the three lists in a block. Different blocks
of that helper use different rank coordinates.

For fixed v use the listing of C_0 from `Ordering.listing` as the entering
order. That listing is a function of the entering set alone. In particular
the next block's order is available once the survivor labels are known.
List the additional labels by **all** l! bijections onto their set. A
fixed listing composed with all permutations gives exactly these lists.
Use the named compulsory label at its prescribed turn. Now define a
compatible record of x to mean the following.

* These lists have the indicated sets and turns, the target index agrees,
  and each listed helper has the indicated rank index in that block.
* For each listed helper, its actual bits agree with the draw on the read
  interval. For each arrival its actual incoming bit takes A to the center.
  A forced bit is the near bit already read in §1.
* The tests of §1 on positions, guard labels, coefficient support, counts,
  branch and tag hold. Require the mask used by every pick to be M(x).

An implementation may replace the full-word equalities of `tracks` by
agreement on these intervals. Equivalently replace `padDraw` by xor off
the read interval, including on entering draws. Such a flip keeps D
unchanged, since the equalities before D and the difference at D are
unchanged. Hence it is involutive. The rank index is untouched.
`lookupRun` uses only a,D and the two rank words, so both the miss
set and the carry are unchanged. Intersecting and adding over the lists
proves the two output equalities for `evaluate`. Conversely every
compatible completion has the same read interval. This proves the
asserted equality of the evaluated mask with the tape mask by induction
along each run. A helper outside its central interval contributes no
resolution. The carry counts are precisely the sizes of C_4.

Here is the finite counting identity to use in place of a pointwise
division by `shiftCost`. For fixed tapes and term data the uniform rank
average projects to one independent target and C+m helper indices per
block, by summing the unused coordinates. For a fixed choice of orders
this projection can be recovered from x by reading each named coordinate.
For each projected rank assignment there are exactly ∏_runs 2^(4−L)
completions to x. Give each completion reciprocal multiplicity and each
order weight 1/l! per block. Count pairs (x, order), including ties
between identical draws. The weight of a physical summand after projection
and distribution, apart from its tape probability and §1 coefficient, is

    R · ∏_runs 2^L,    R = ∏_z 1/(N^(1+C+m) 16^(C+m) l!).        (2)

Indeed 2^L/16 = 1/2^(4−L). For a fixed x the map from orders to the
lists of named labels at its ordered arrivals is injective. Inverting
the permutations gives the `align_labels` convention. In the reverse
sum allow all injections satisfying the named conditions. There is no
permutation of the C entering runs to sum. Fixing x fixes M, all slot
prices, exit dates and counts, all free tests and the full flag sequence.
Therefore the original coefficient depending on M can stay inside the
sum throughout. A proof using `pool_histories` should first multiply
the record inequality by the indicator that the evaluated mask equals
the mask of the term, then sum that mask. Summing an unrestricted price
once per mask would give an invalid multiplicity.

## 3. The per-history inequality

Fix x and the near alternative. Sum over tapes and over the term data
of §1 including all named additional arrivals, keeping compatibility
from §2. Weight by uniform tape probability times the small-list and
pick coefficients. Call the result T(x). All dates, positions of
ordinary requests once picked, arrival turns, exit turns and numbers of
survivors are now fixed. No label of a future arrival is fixed in advance.
For a rejected x the contribution is empty. For any other x we prove

    T(x) ≤ π_S β H[d] (G/B)^n ∏_{s∈U} H_s
           · ∏_z [(p−C)_l / (2B)^l] · ∏_runs 2^(−L).             (3)

Multiply (3) by (2). All read lengths cancel. The remaining bound is
β H[d] Q(x). Sum x, then the disjoint near alternatives. This gives
(1), since the two values coincide in the free case. This derivation
also covers empty lists, zero prices and ties of slot numbers.

Here are the precise relaxations for (3). Start by restricting the
owners to the exact set S and taking out π_S. Other owners are independent
uniform on the u−1 remaining owners. Include the following records.

* At zero assign entering draws in listing order to S. From each incoming
  boundary propagate survivors using the fixed draws until their first
  divergence or the next boundary. Relist survivors there by their label
  set. At an additional arrival on turn t request the position
  A_t = w_t+1024+b_t, with b_t the target bit, and the opposite bit.
  Use the name at that ordered draw as the helper. At a near A use the
  existing marker assignment and the specified bit. Propagate its run
  if it arrives. Otherwise release at distance one. Never create an
  independent copy of that marker.
* For each selected first marker request its translated position at
  j+1+age. For an ordinary pick request exactly its footprint sites.
  D_t = w_t+1024+1−b_t. O at t+1 is w_{t+1}+1024 plus 2 for b_t=0
  and minus 1 otherwise. X at age i and coordinate a is
  2^i(4w_t+3(1−b_t))+1024+a at t+2+i. At 44 request n specified
  offsets on distinct outside labels. A shift tuple can repeat offsets.
* Keep distinctness of first-marker labels, distinctness of the block's
  run labels and distinctness of the guard labels. Enforce all equal-date
  conflicts. Drop only negative tests for unspecified visits and
  unrecorded arrivals. In the enlarged sum, propagate the recorded
  survivor sets, ignoring any unrecorded coincidences. A positive
  original term has exactly those sets, by induction from S using its
  full fresh lists. Thus this rule introduces no choice of survivor
  labels and covers every original term.

Process the requests by date, with deterministic ties, including an
index for equal A slots. A position is inspected before the turn at
that date. Reserve a label through a prescribed run and release it at
the site after its diverging bit. A continuing center has no intervening
contact. One can process its bits one at a time, scheduling them from
the current run. In the induction below a future continuation label
is determined by the prefix, and every such bit has one allowed value.
The total number of read bits still to come is fixed by x and time,
even though the names of later survivors can vary. The A entry bit
is separate, including when it is the last turn of the block.

For clarity the elementary separation checks used in this procedure
are as follows. In the last-nine-bit frame, remove the advanced origin
and 1024 and write v for the common target suffix integer. A and D
are v,v+1 in some order and O is v+2 or v−1 according to parity.
The X interval from t at a distance a=2,…,9 is

    4L floor(v/(4L)) + 3(1−b_t)L + [0,L],    L=2^(a−2).

The younger intervals lie in the target half of this four-quarter
block. For a=2 check the four residues of v. This separates all these
requests at a date. Within a root use the union of the tip sets, so a
shared endpoint is one request. The analogous first-frame intervals
are [0,2^i] and [2^i,2^(i+1)] at j+1+i. The boundary exceptions
were handled in §1. At a guard head use the six offsets and exclusions
of §8. For j=35 the first age-eight interiors at 44 have displacement
514…1023 in the oriented frame, so even this tie adds no conflict.
Centers, freshly diverged centers and ongoing prescriptions cannot
supply another simultaneous site. Repeated guard or A positions have
distinct labels by construction. This verifies that no two different
charges for a site on a single label require a zero-length transition.

## 4. Chronological sum with a fixed matching

All position numerators in §§4–6 have denominator B. For each partial
assignment remember the last prescription on each label. A released
record stores its site and date, and a source identifier for an ordinary
or first marker. A run release instead has an exit identifier. A
near A has only its run or immediate exit record. For a positive
prescription of the prefix, future unconstrained bits after a record
are fair. This statement can be proved by enumerating prefixes on
each label and factoring the suffix sums. No transition probability
is taken conditional on being the last visit, on future misses or on
the absence of an extra contact.

For a previously unused outside label, at date s the available
unreduced interval of u·2^s consecutive integers has one interval
of length 2^s removed. A residue class occurs at most
ceil(u·2^s/2049)−floor(2^s/2049) times. Thus take

    L_s = max(q, q B (ceil(u·2^s/2049)−floor(2^s/2049))/((u−1)2^s)).

First reject unsupported contacts. The initial frame before s=7,6,5
respectively has width at most 1024. The opposite sites lie outside
the reachable interval, including first sites before reflection
([First §6](Uniform2754WorkerThreeEarlyFirst.md#6-schedule-domination-and-elimination)).
A positive position request on one of these dates is impossible.
On a supported date a fresh basic numerator is ≤ L_s/q.

From a released site y at lag v>0 the next location lies in
2^v y+[0,2^v) modulo 2049 with equal weight per integer. For v≥11
the number of representatives is ≤2^(v−11), since this integer is at
least 2^v/2049. At shorter lags there is at most one. Split off a
basic numerator at most 1, and an excess

    Δ(y,destination) = (2^(11−v)−1) · 1[reachable],    1 ≤ v ≤ 10,

zero otherwise. Keep the exact last-record requirement when choosing
the excess. At a basic choice with D distinct excluded labels the
sum is ≤ (q−D)L_s/q ≤ L_s−D. D counts earlier first markers at a
first site, and C plus the number of earlier additional arrivals of
this block at an additional A, in chronological order. These names
are already fixed on the prefix and distinct. For a later A in the
same block the entering names remain excluded even if they exited.
No further deduction is taken for a compulsory label. Everywhere
else take D=0. If a label is unavailable for two reasons it still
counts at most once.

From exit displacement ±1 the displacement after v steps has absolute
value at most 2^(v+1)−1. For ordinary contacts only lag ten can give
positive excess. Its source is turn s−11, hence at most 34. Add e
for s≥11, plus 2 for u=16 and 11≤s≤14. At the guard only lags nine
and ten can give excess. Their exits are from turns 34 and 33 of
the same block, so add 3e total. An immediate near exit is separate.
For ordinary heads add one at s−j=12,13 on triples and 12,…,17
otherwise. The guard corrections in §6 include its possible lag nine.
All exit accesses are paid as part of a nonhead price, with no need
to retain their matching restrictions. These estimates use only the
actual number of prescribed exits, C+m−h, adjusted by two at the
first block of width 16, in blocks zero through eight.

For other excesses draw an edge from that last marker to the head.
There is at most one predecessor and one successor per contact because
using a label replaces its record. Freeze this partial matching before
summing assignments. Induct backwards on the remaining chronological
list with an arbitrary compatible prefix. For a prescribed head, the
tail fixes its unique label. If its last record is wrong, pay zero.
Otherwise pay Δ/B. For a nonhead, sum the basic terms and the exit
allowances just proved. In each branch use the same upper bound on the
remaining suffix, which holds for every compatible extension. A
prescribed bit contributes 1/2 in either branch. The induction starts
with the empty list of cost one. Removing restrictions on the matching
afterwards can only enlarge this sum. In particular this argument
handles a head becoming a tail. Running it with all names specified
in advance and multiplying by a count of names would lose the
last-record condition.

## 5. Eliminating the roots

For fixed remaining requests eliminate whole roots t in increasing
order. Ordinary positions in the last nine turns have coordinates
1024…1536, whereas earlier sources within that frame propagate into
[−256,767] modulo 2049. The first-frame bound includes both endpoints.
Thus any ordinary head of a source rooted at t has date at least t+10.
The latest site at an early root v is v+9. Guard heads at 44 have
minimum root lag nine. No root t≥36 can have an outgoing edge.
These are the displacement tests of [Sites §§3–4](Uniform2754WorkerThreeEarlySites.md).
A and guard requests are sinks. Release of an A run is already paid
as an exit.

Here is the induction invariant. For a remaining matching every nonhead
has its basic numerator, less the applicable D, plus its exit allowance
and the incoming increments of eliminated roots. A head still uses its
edge alone. The product of H factors of eliminated roots is outside
the remaining sum. The next root has no incoming edge left. Fix the
remaining monomials and matching and a subset of its nonheads to be
supplied by this root. For ordinary root t use the inequality

    Σ_{K⊇J} coeff(K) ∏_{y∈K} price(y) ≤ H_t ∏_{y∈J} α_t(y),       (4)

where J consists of the distinct assigned tails and price includes
the increments already received, in probability units. First use
(4) with injective tails, then relax that injection. Each head y
now receives at most Σ_x α_t(x) Δ(x,y) in numerator units. Sum all
subsets by distributivity. Each remaining nonhead either keeps its
previous price or receives this increment. In particular each site's
deduction stays on the original basic price. A first root uses the
simultaneous inequality of §6 instead of (4). The same distributive
step applies. This proves the invariant also when multiple heads
occur at the same date. At a prescribed edge the receiving site must
remain a possible destination of earlier roots until its own elimination.

For reference, the following finite inequalities supply (4).

* Before j, use D,O only. With a supported alternatives, use a times
  their maximum price and α=1/a on supported singletons. If a=0 the
  sum is empty. At j use §6.
* For j<t≤35 the actual terms are antichains of at most four marker
  sites in `Later.family`, with the integer coefficient of the shape
  divided by 2^80. Take the maximum coefficient for repeated keys.
  For largest weight R in shape K there are at most N(w,R) choices
  in class w. Start with (2,129,65,33,17,9,5,3) for w=1,2,…,128
  in powers of two. Subtract R/w−1 for 2≤w<R, since those centers
  are strictly interior to the chosen largest interval. Choose largest
  sites first. Provided the prescribed sites are possible, extensions
  number at most ∏_w binom(N(w,R)−J_w,K_w−J_w). Impossible choices
  give zero. No ordering of prescribed sites is counted here.
  Set D₀=32B and Y_w equal to the enlarged integer price at scale D₀
  from [First §7](Uniform2754WorkerThreeEarlyFirst.md#7-the-forward-prices).
  Use the larger of the interior and endpoint dates, with floor 32.
  Sum the extension count times the coefficient numerator times
  D₀^(4−|K|) ∏_w Y_w^K_w to obtain v_J. Include the D and O terms
  (Y_D+Y_O)2^80 D₀³ only at J empty. An empty shape has one extension.
  Let h=v_empty. Use t_w = Y_w times the corresponding entry of
  (1,2,4,8,17,42,76,250). Choose F with
  F^a h ≥ (2^25·2^20)^a max_{|J|=a} ceil(v_J/∏_J t_w)
  for each a=1,…,4. Then H rounded up from h/(2^80 D₀^4) on the
  2^−88 grid, and α_w rounded up from t_w F/(2^20·2^25) on the
  2^−25 grid give (4) by multiplication. For a direct singleton use
  α rounded up from Y_i 2^80 D₀³/h. The positive coverage of the
  actual polynomial is separate from this extension estimate.
* At 36≤t≤42 let p be the maximum incoming marker probability on
  t+2,…,45. Start at zero and iterate p²+2pv+v²/p for 44−t steps.
  A half selects the edge marker or recurses. Two recursing halves
  can share at most one marker on their inner boundary, giving the
  divisor p. Repeated unions only increase this upper sum. The
  checked inputs have 0<p≤1. At 43 use one far marker. Add D and O
  separately. No selected-tail inequality is needed for these roots.

The full price P_s before deduction is computed in forward date order.
A root through t+9 is priced before it can affect t+10. D and O add
α_D(s−10)+3α_O(s−10)+α_O(s−11), plus 3α_D(s−9)+7α_O(s−9)
at a guard. For X at lag n=s−t and age i use v=n−i−2. For positive
v≤10 the reachable interval starts at
3(1−b_t)2^(n−2)+(2x−1)2^(v−1) and has length 2^v modulo 2049.
Sum Δ times the corresponding α over sites reaching the head. Take
the common suffix maximum through n=13 and separate maxima for
14,…,19. To implement the first maximum extend the suffix by one
older bit at each step, preserving its younger bits, and take the
maximum incoming accumulated value at each state with identical
remaining forms. At guard lag nine include both forms. This is the
finite transfer of [Sweep §4](Uniform2754WorkerThreeEarlySweep.md).
Every actual suffix describes one such path. Add §6 and round
up to multiples of 1/32 in numerator units. Use full P for all
root acquisitions. Only at sinks may one skip post-j roots in
preceding blocks whose flag bit is zero. The recurrence for f in
§1 proves by induction that no such root was requested. A previous
block at distance one has maximum lag seven, so A uses floor(f/2).
Only block eight among the last three can affect the guard, giving
floor(f/4). The maximum A ceiling p therefore bounds the remaining
l sinks by ∏_{a<l}(p−C−a)/B. The n guard sinks cost (G/B)^n.
The extra l incoming bits, the near bit when applicable and all
run bits are still separate.

## 6. The first root with prescribed outgoing heads

Use `firstPlan q r` with r the ceiling of the largest full incoming
numerator at j+1,…,j+9, ending instead at j+2 on triples. Keep only
supported sets, using the first supported date test before any
reflection. Let A be a large set with m₀ members, gap R in cells,
η absent ends, and small demand c₀. Take depth h=2,…,6. For an
open depth-nine cell at s=j+10 follow v=min(h,46−s) steps. At each
level a send can account for at most q positions before expansion.
The union bound on images therefore gives

    M_h(gap) ≤ 2^h |small-covered gap| +
               2^(h−v) (K_{s+v}+q(2^v−1)).

The extra doublings after the terminal date are of sets only.
Use K_46=q. The second term is bounded by `FirstBooks.C q h`
by the window calculation of [Deep Middle §1](DeepMiddle.md).
The unrestricted h=2 gap image has 4R elements. Hence take
the maximum of the five nonnegative ceilings of the difference
divided by 2^h when m₀≤5 and R≤144, otherwise take
max(0,R−floor(C₂/4)). Subtract 4η with saturation. These losses
cover the nested small endpoints at the two ends, leaving c₀.
An interior small site has weight equal to its intersection length
with the gap, at most eight. Their total is ≤3R. On the witnessing
route the occupied weight is at least c₀. After a selections the
remaining weight is at least c₀−8a. Thus, summing over ordered
distinct witnesses with successive factors weight/(c₀−8a) gives
at least one by induction. This is the cover used to obtain the
left side of (1). If c₀>8(q−m₀), request one more label than remains.
The term vanishes by joint injectivity. Omit m₀>q outright.

For other sets take k₀ initially zero and increment while k₀<q−m₀,
8k₀<c₀ and

    (r−m₀−k₀) 3R max(1,1024(k₀+1)/(26R)) < B(c₀−8k₀).

At R=0 take zero. This is exactly the integer cross multiplication
in `extendList`. The length is chosen before outgoing heads are fixed.
With no excess factors the acquisition is at most

    P = (r)_{m₀+k₀} B^(−m₀−k₀) (3R)^k₀ / ∏_{a<k₀}(c₀−8a).

The first m₀+k₀ chronological names are distinct, giving these
falling factors irrespective of the list order. For the bound on
the weighted sum one can now relax repetitions. A triple has three
large sites, no small sites and no discount. These are precisely
the central age-one interval together with left and right endpoints
of ages (0,1), (1,0) or (1,1). Exclude these three sets from the other
branch. In particular a triple requires support at j+2.

For a head y put n'=date(y)−j. A donor of age i and coordinate a
propagates over v=n'−1−i>0 steps to
(2a−1)2^(v−1)+[0,2^v) modulo 2049 relative to the advanced first
origin. Use the following simultaneous estimate for any *named*
set Y of heads, with the near tag fixed.

    Σ_{first terms, injections Y→first sites}
       acquisition · ∏_{y∈Y} Δ(tail(y),y)/B
       ≤ H[d] ∏_{y∈Y} (d_{n'} + 26ρ_{n'})/B.                  (5)

On triples set ρ=0. Here and below one may include the marked near
A among potential donors for an upper bound even though its actual
release has already been dealt with. On ordinary heads the direct
numerators for n'=10,…,16 are

    triple   7, 4, 2, 0, 0, 0, 0
    other   13, 10, 7564/1143, 1601/381, 1708/1143, 244/381, 244/1143.

Use zero outside this range. Set ρ_n=2^max(n−12,0)(2^(20−n)−1)/511
for 11≤n≤19 on the other branch, zero elsewhere.

For a proof of (5), separate the direct donors (endpoints and interior
ages one and two). On the other branch discount a far endpoint of age i
by min(1,13/(2^(i+2)−1)), and a near endpoint by
min(1,7/(2^(i+1)−1)). Multiply P by the reciprocal product σ for
endpoints present. Each has at most one successor, so this pays all
choices. For each head, the maximum discounted direct sum is the
column above by [First §4](Uniform2754WorkerThreeEarlyFirst.md#outgoing-geometry).
A finite check loops over valid direct subsets with private cells
and at most one zero-age site, and destinations in [1536,2048] for
ordinary ten or all residues thereafter, using the displayed image
interval. Drop distinctness of direct tails only after this discount.

For interior ages 3,…,8 the sum over possible coordinates at a fixed
age i is ≤(2^(i+1)−1)ρ_n. At ten no positive interior coordinate
can reach an ordinary head. Thereafter the intervals are disjoint
before reduction, of total span <2^(n−1), giving at most
2^max(n−12,0) hits. The excess divided by 2^(i+1)−1 is largest
at age eight. Fix a subset of a+b remaining heads. For b assigned
to ordered small places there are (k₀)_b injections. One specified
place costs at most 3·1024ρ_n in place of 3R by summing
2^(9−i)(2^(i+1)−1)ρ_n over ages six through eight. After extracting
26ρ_n per head, multiply σP by (k₀)_b (1024/(26R))^b. Use one
for b=0 and zero for b>k₀.

For the other a heads delete their large interior sites in named order.
The remnant has the same endpoint ages and the same first age capped
at two. The gap g' in units of four cells is at least a because every
deleted member had a private unit. With D deleted length in these
units the final gap g satisfies max(0,g'−D)≤g≤g'. At a=0 use g=g'.
For final size ≤5 and g≤36 enumerate completions at fixed remnant
and age multiset, keeping the largest admissible σP times the
small-place multiplier, using each completion's actual five-depth
test. On the other part maximize over that gap range with the simple
test and the final-size restriction. An empty maximum gives zero.
Only then sum the erased coordinates independently. The ordered-age
multipliers by D are the coefficients of

    (15 X^16 + 31 X^8 + 63 X^4)^a / 26^a.

The remnant and the coordinates of the named deleted sites recover the
full set uniquely, so there is no further number-of-completions factor.
Choose the a heads in binom(a+b,a) ways. For fixed a+b sum over a
and remnants then bound uniformly over a+b, separately per tag.
This is the `Sieve` front calculation of
[First §4](Uniform2754WorkerThreeEarlyFirst.md#computing-the-maximum),
rounded upward on the 2^−224 grid. For the grouped bin ≥7 the sum
of individual maxima over b≥max(0,7−a) dominates every fixed
cardinality. For triples sum P over supported triples of the given
tag. Expanding direct versus remaining choices proves (5), without
a maximum depending on a subsequently chosen tape.

At the guard use the following additions to its existing integer
numerator for each flag. They are zero for n'≥17.

| n' | 9 | 10 | 11–12 | 13–16 |
|---|---:|---:|---:|---:|
| triple | 15 | 3 | 3 | 0 |
| other | 27 | 63 | 3 | 3 |

At nine the target is in [256,511]. Earlier positive coordinates
have displacements in [−510,127], and age-eight interiors were
checked in §3. The only possible donors are nested far endpoints,
at most one. The maximum is 15 or, with discount, 403/15. At ten
allow all destinations. The direct bound is 10 or 22 by the
depth-nine interval calculation of [Deep Middle §2](DeepMiddle.md).
The interior ratio is at most 31/15, giving additions 10−7 and
ceil(22+26·31/15−13). At later lags the ordinary donor bounds
already include all residues. For an immediate near exit add three
at n'=age+11, retaining the unit at age+12. These additions work
in (5) with ordinary and guard heads together since the same
endpoint discounts and per-head interior estimates were used.
This closes the first-root step. Multiplying the resulting nonhead
prices, using the separate bit factors in §5 and restoring π_S,
proves (3).

## 7. Recovering the event and averaging targets

The lower cover used here is positive throughout. On a retained
`deepAt` draw choose a minimal large family preserving the occupied
union in the first frame. Strictly increasing starts and ends and
the strict first-to-third separation follow from a private cell in
each member. Both age-zero endpoints would give Immediate.
`deep_route` and the ordered-list argument in §6 therefore supply
a route charge of at least one. All its selected sites have a joint
injective assignment by marker distinctness. Choose the actual S,
timeline, counts and mask. At an earlier unresolved turn the first
date predicate gives D or O. At a later one with neither, the
unvisited outer child is joined. Through 35 use the cyclic coverage
bound with the two age-seven endpoints removed at 35. Thin the
occupied intervals to an antichain preserving their union. The
positive polynomial of [First §5](Uniform2754WorkerThreeEarlyFirst.md#positive-polynomial)
covers it. In detail one branches on lengths 128 then 64, stopping
at the demand or four sites. In a residual branch the occupied
smaller weight divided by the residual demand is at least one.
Take the specified power through the remaining degree, identify
repeated indicators, cap coefficients at one and round up. Any
active capped monomial already pays one. The resulting terms are
in `Later.family`. Use `Wave.valid`, the cyclic book and
`Later.Words.complete` for the same q and coverage at that slot.
At 36 through 43 use the half-tree cover of §5. A free turn omits
only its payment. Multiply the positive bounds. Every occupied
footprint has a consistent assignment, so this yields the expanded
trial of §1. All restrictions by t, S and the exit bracket are on
the original draw before deleting negative tests.

In (1) the sum of Q is independent of the actual target directions
at fixed c. For every draw xor its directions with the difference
of the old and new target direction words. This preserves every
comparison, carry, flag and fee, is invertible, and fixes the rank
indices and slots. This justifies `shift_cost_sum` even when the
observed target bits selected c. Sum (1) over tags and average the
unconditioned target. Reflection conditional on its bit at j
preserves the uniform d-bit suffix. The first one at position a has
mass 2^(−a), a=1,…,d. The all-zero suffix has mass 2^(−d), split
equally by β. Equivalently enumerate 128 words of six bits and
one separate exit bit. The normal, free and forced coefficients
are exactly `Cases.mixture`. They already include H[d].
No division by the probability of selecting a marker occurs.

## 8. Guard and entry computation

First take n=0 and the unique empty offset list. This bounds the trial
without a guard by the pre-guard price times π_S. Independently retain
all surviving centers and choose a minimal set of additional witnesses
for the four guard bits. Each has a private bit, hence there are at
most four. A useful noncenter shift solves 4x equal modulo 2049 to a
difference of two integers in [0,3]. Thus its displacement belongs to
{±512,±513,±1024}. Use ordered injections and divide by n!. Repeated
offsets are allowed. The factor n! counts the orderings of names.

For the tested helpers keep positions through 44 and their true
columns. For each untested helper keep 45 directions. Use the reversible
one-bit extension and projection of `Uniform2752LargeSweepColumns.compare`
and the corresponding target column swap. Here is the needed
dependency check. At 44 O has displacement ±1023. Only the two
deleted age-seven endpoints of the ordinary root 35 could meet a guard
offset. The first-root tie at 44 was handled in §3. At 45 use the
retained tips including only the far marker at root 43. For a suffix
integer v and retained coordinate a after subtracting 1024 the
possible parent offsets are

    1025(1024+a−v+(v mod 2)−b) mod 2049,   b=0,1.

They exclude zero, the six useful offsets and ±1023 by
[Sites §3](Uniform2754WorkerThreeEarlySites.md#simultaneous-contacts).
This is a finite test over the nine-bit frame, t=36,…,43 and the
retained age and coordinate. A newly exited label is also too close.
Therefore no tested column supplies a bit in a required date-45
position. With these tests the trial and rank masks use the same
prefixes in either comparison. The column weight can be applied
at a fixed terminal center set and named witnesses since the count
depends on their number and offsets only.

For h centers let D(h,n) count the successful tuples of target,
h center and n additional columns, summed over the ordered offsets.
All columns have 1020 possibilities. Compute this count by initializing
an empty four-bit union separately per target column, extending by
each center column then each (shift,column) pair, adding multiplicities
at equal unions. Read full union and sum targets. This includes the
common target once. Apply the fixed-offset estimate (1) before summing
the counts. The resulting guard multiplier, using the two estimates for
the same nonnegative sum, is

    min(1, Σ_{n=0}^4 D(h,n) (G/B)^n / (1020^(1+h+n) n!)).

Use the minimum after summation or use that a sum of minima is at
most either total. Finally sum initial sets to obtain
binom(q,C₀)π_S. This is the position and column comparison required
by `covers_histories` and `scheduled_contact`.

To evaluate a block fix its target index. For a mask I of required
misses let L(J) count helper indices whose digits are strictly below
the target on J. At start a the intersection numerator, with Y
marking survival, is

    U_a = Σ_{a≤d<4, d∉I} 2^(3+a−d) L(I∩[a,d))
          + Y 2^a L(I∩[a,4)).

There are d−a equal bits followed by a difference in the first
term, all remaining bits equal in the second. Take the coefficient
of Y^h in U_0^C (Σ_{i supported} U_{i+1})^l times the compulsory
U_{i+1} if present. Sum over target indices. For an exact mask M
sum these integers over I⊇M with sign (−1)^(|I|−|M|).
For each draw this alternating sum is exactly its equality indicator,
so every resulting integer is nonnegative. No rounding or contact
bound enters the signed sum. Multiply by the block factor in Q,
the mask fees and the transition indicator. For the enhanced table
round the nonnegative word probability up to 2^−320 in both
contractions. This gives exactly the ordinary and single-change
matrices with the stated front and guard factors.

## 9. Brackets, numerical comparisons and the two First rows

Use caps (33,18,12,…,12) on counts at dates 0,4,…,44, and m≤14
in every block. With the full record, the number of exits in a block
is C+m−h by telescoping the four differences of central sets. Let M*
be the maximum over blocks 0,…,8 of that number, subtracting two
with saturation in block zero at width 16. There is no supported
arrival in block zero. Thus M*≤33, since the other blocks have
C+m≤18+14. Choose the least endpoint ≥M* from 1,2,3,5,8,13,20,33,
also inserting 4 at (u,q)=(32,29). This partitions the retained
draws. Applying (1) at fixed t does not relax this partition.
Blocks nine and ten have only the permanent caps.

Use the following contraction to transcribe the finite arithmetic.
Fix the endpoint's entire tariff, including the flag prices, in
both copies. Let X_z be the normal block matrix summed over m and
masks, and Y_z the sum of single changes at its four positions,
with their front coefficients. X uses the ordinary price at all
missed positions, including the dummy one at j. A free change
uses `M.erase` at its turn. For a resolved turn the product is
unchanged. A forced change reads the compulsory word and m−1 additional
words, and vanishes at m=0. Initialize the ordinary vector V at
the binomial owner weights and flag zero, and Z at V times the
normal front coefficient. The forward identity is

    V' = V X_z,       Z' = Z X_z + V Y_z.

Use the same transition on both sides of each bracket difference
with the appropriate exit test imposed per summand, before adding
over m. End with Z times the guard vector. This expands exactly
one normal coefficient or one modification and never two. The
backward implementation uses a plain continuation g and a changed
continuation h. Start with the terminal vector and zero, and replace
them by Xg and Xh+Yg using the old pair. Combine the normal term
with the changed term at block floor((j+1)/4), then use just X in
earlier blocks. This is `FirstRow`'s pre/head/tail convention.
Equivalently insert the normal coefficient in this head's modified
entry as normal times the head's plain entry. Keep front integers
over 2^231, including the factor 128 for six target bits and one
exit bit.

For the exact sum at endpoint e subtract the contraction with the
previous exit test from that with the current test. Use zero as the
entire subtrahend at e=1. Path expansion gives exactly the same
nonnegative products multiplied by the difference of nested
indicators. Thus entry enlargement on both paths is valid **before**
directed evaluation. Round up the guard and each backward output
in the outer calculation and down in the inner one on the 2^−200
grid. Use the same enhanced word coefficients in both. Monotonicity
of each individual action proves the desired upper bound. There
is no monotonicity assumption about a difference of two rounded
products. This gives the `Quoted` witnesses with R(e,j,branch)=r
of §6, the built enhanced row, and cap its directed value. Sum only
supported branches, as in `dates_le`.

For a finite replay use the tariff, coefficient and integer tests of
[First §§7–9](Uniform2754WorkerThreeEarlyFirst.md), [First Interval](DeepFirstInterval.md)
and [Deep Middle](DeepMiddle.md), including the common coverage words.
For every u=16,32,64 and q=29,…,45, sum over the two branches and the
endpoints, separately for j=0,…,25 and j=26,…,35. For the early sum
only add

    S(a,b) = binom(q,a)/u^a + binom(q,b)/(16u)^b
             + 10 binom(q,13)/B^13 + 11 binom(q,15)/1024^15

with (a,b)=(34,19). Multiply each resulting sum by W and take its
ceiling. The unsplit integer outputs are the successive differences
in `Uniform2752LargeOriginalCaps`. On (32,29) only, the old (3,5]
and new (3,4], (4,5] intervals in ticks from
[Deep Full §2](Uniform2754WorkerThreeDeepFull.md) give these
outward comparisons.

| Row | old lower | first new upper | second new upper |
|---|---:|---:|---:|
| Early | 4852425.043877 | 2676529.055882 | 657643.661256 |
| Middle | 106434.115835 | 62654.442015 | 14320.388608 |

The floors of the gains are at least 1518252 and 29459.
For unchanged remainder z use ceil(z+y)≤ceil(z+x)−floor(x−y).
This gives `firstPrice` and `midPrice` row by row, hence
`first_row` and `middle_row`. In particular the middle price
bounds only the retained contribution.

## 10. Sweep

On live q≥46 work with regularity, with no selected first slot.
Use (29,15,12,…,12), m≤14, and endpoints 1,2,3,4,5,8,13,20,29.
The same telescoping gives coverage through 29. Fix the bracket,
counts and arrival profile as in `sweep_of_words.contact`.
Use §§2–5 with no compulsory label, no first marker, no modification,
no flags and ordinary requests at every miss. The first-marker
restriction on labels is absent. Drop the A deduction if desired,
as the sweep prices do. This changes the arrival numerator to P^m,
where P is the largest applicable A numerator in the block.
Use (2) with every arrival additional. The proof for a fixed x
again frees all bits after divergence. In particular it applies to
a sweep helper whose run starts on the first turn and terminates
within the block.

Here are the changes to (4). For t≤35 take the depth-eight demand
c_t of [Deep Sweep §2](DeepSweep.md). At date s=t+10 use
r=min(3,46−s) and the open-cell cap
min(256,floor((K_{s+r}+q(2^r−1))/2^r)), losing two more covered
cells at t=35 for the two omissions. This is the iterated distinct
two-child bound on windows through width 1024. With Z the occupied
weight below 128, take D+O plus the three weight-128 singletons
and (Z/c_t)^d, d=4 through q=51, 3 through 60, then 2. If no
singleton occurs, Z≥c_t. Reduce repeated variables to one occurrence.
When its formal price reaches one, the alternative constant one has
no outgoing tails.

More explicitly let r be the largest full numerator through t+9
on this root. For a prescribed subset J of small sites, compute V_J
by enumerating ordered d-tuples of small sites containing J in their
distinct set K, adding the product of their d lengths times
r^|K| B^(d−|K|). Allow even the omitted endpoints in this upper
calculation. Put M=V_empty, Y=r B^(d−1)c_t^d, N=M+5Y. The
unrounded empty cost is N/(B c_t)^d. For the nonconstant choice
use singleton rates ceil(2^23 Y/N) in units 2^−23. For small
sites take rates ceil(h V_single/M) in these units where
h^a N ∏_{x∈J} V_{x} ≥ (2^23 M)^a V_J for a=|J|=1,…,d.
Multiplying these inequalities proves (4). Zero contributions
may be dropped. The mixed differences of [Sweep §4](Uniform2754WorkerThreeEarlySweep.md)
are the same counts, by expanding each tuple and retaining it
exactly when all prescribed variables occur. The later roots,
exit allowances, incoming form maxima and guard are as in §§4–8,
omitting first increments. The clearing of the three flags is
disabled. This gives the fixed-profile probability bound with
`startMass`, eleven word entries and g_e(h), the guard price.
No probability is divided by the mass of the profile.

Use the exact-mask coefficient calculation of §8 with b=0, the
sweep prices and no test at j. This specifies the `Words` data.
Equivalently use a common finite sample type padded by zero
weights outside each block's rank alphabet. Sum profiles inside
the two cap filters before contracting. With the 2^−176 backward
grid the exact integer loop is the one in
[large_sweep_nine.py](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af03faba05a079265e086eca4058e761332cdea9/generators/large_sweep_nine.py) and
[large_sweep_budget.py](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af03faba05a079265e086eca4058e761332cdea9/generators/large_sweep_budget.py).
For each e subtract the downward previous-cap contraction from
the upward current-cap contraction as in §9. Multiply the initial
outputs by binom(q,C)(u−1)^(q−C) and sum over C and e before
dividing by 2^176 u^q. Replaying the reference data gives
`ninePrice` with those rates. The permitted comparison is even
weaker, ≤1001/1000 times this nonnegative result. Use `nine_room`
and add S(30,16) once, yielding `sweepRetained`. The integer
ceilings sum by width to 1199707, 4037459 and 47150.
The nine-endpoint calculation and its relation to the old
eight-endpoint budgets are tabulated in [Retained H1 §2](RetainedH12752.md).

## 11. The remaining eight dates

These use the unrestricted comparison. There is no first-root
assignment or exit partition to combine with these dates. Here is
the interface to the separate [joint census proof](DeepJointCensus.md)
and [terminal proof](DeepFinal.md), to specify exactly which results
to transcribe.

For each j=36,…,43 use stop s=40 at j<40 and s=44 otherwise.
Pull the constant unit cap through the bucket average exactly once.
Partition the occurrence charge into the nine complete pieces.
At stop 40 use `outerDraw`, `regionBound` and the folded cohort
identity for each degree 3,…,10. Keep the remaining piece separate.
At stop 44 apply `closeOuter`, `guardAt` and `bySize` to the sum,
then sum the ordered inventories for degrees 3,…,q. This step
requires no componentwise bound at stop 44.

Keep c, the center count, jointly with profile π=(a,h,z).
For a fixed c multiply the offer **fee** by the indicator that its
decoded center count equals c, leaving tests and labels unchanged.
Restrict the physical coverage statement by the same indicator.
The positive witnesses for this fee are original positive witnesses.
At the last frame `Core.center` and `decoded_C` give state.center=c.
Use the old terminal function times 1[min(q,state.center)=c].
The nonnegative continuation inequality in `frame_step` applies
backwards to this terminal, then `box_root` and `root_bound` give
joint mass including reserve fees at most N(c,π)/2^256. Summing
this terminal indicator over 0≤c≤q is exactly one on every state.
Thus the old marginal is preserved. With the cutoff of the prefix
fold, deletion can only decrease the integer transitions. The
weighted loss bound E₀ of [Prefix Fold §5](Uniform2754WorkerThreePrefixFold.md)
applies before the terminal filter. Each missing state has one c
and at most two compatible profiles. Therefore the surviving
weights y(c,π) lose at most 2E₀ in total numerator units.
This argument is needed even if the marginal bound is already
available.

Let Q=2048, D=2^(s−1−j), J=Q/D, δ=1[s=44]. Use

    e_d = [X^d](1+8X)^h(1+4X)^z(1+2X)^(a−h−z)(1+X)^(q−a),
    U = (Q+δ+Y+Z)^(q−a) (Q+4δ+4Y+16Z)^(a−c)
        (Q−(1−δ)J+JY)^c,
    P_r = Σ_{i,b} [Y^i Z^b]U · V(i+r,b),    r=0,1.

The lane comparison of [Guard §3](Uniform2754WorkerThreeGuard.md)
gives the selected elementary symmetric coefficient e_d. Only
noncenters are selected. Their removed factors of U/Q^q can be
reinserted since each normalized constant is at least one. Keep
every center factor, especially the zero constant at j=39.
The reserve product already occurs in the joint weights. Add one
state of weight 2E₀ at (q,3,1) with each P_r separately maximized
over c. The sorted selection rates dominate every profile, and
replacing an old noncenter by a recent one increases coefficients.
No monotonicity in the center count is required.

Use the exact V and denominator B_s of [Deep Final §3](DeepFinal.md).
At stop 44 this is the merged invoice scaled by 1020^5. At 40
use denominator 1020^5·2025·32400^8, the exact direct rows through
eight lanes and the full row mass 2025·32400^8·6^t times the
maximum terminal continuation for larger rows, as in that section.
The exact rows are nonnegative after signed mask recovery, and
the continuation is increasing in its first count by the binomial
formula there. For path counts N(d,g) of height H=45−j use the
following recurrence. Start at (a,b)=(−1,0). For each 0≤i<H and
each multiple x of 2^(i+1) in [0,2^H], clip [x−2^i,x+2^i) to
[0,2^H), giving [L,R). If a<L≤b<R, extend to (b,R) with one
more interval. At R=2^H count the path once with total length d
and last generation g=H−1−i. Discard lengths above 45. Sum the
following pairs against d! N(d,g), calling the results A_d,C_d.

* At 40 and j=39 take (0,2^g).
* At 40 and j<39 take (D−1[g=0],2^g).
* At 44 take (D f,f 2^g) with f=1 for d<11 and 2 otherwise.

They are the off and carried counts. The latter moves the first
terminal index by one. Substituting in the positive inventory
comparison gives, for each ordered degree used above,

    T_d = W Σ_states y e_d (A_d P_0+C_d P_1) / (2^256 D Q^(q+d) B_s).

At 40 use additionally

    T_* = W min(1,2q/2^H) Σ_{d=11}^q
          2 (Σ_g N(d,g)) d! Σ_states y e_d / (2^256 Q^d).

Indeed the template bound [Deep §5 (5)](Uniform2754WorkerThreeDeep.md)
uses at most Σ_g N(d,g) paths and twice the product of distinct
owner rates. Summing injections gives d! e_d/Q^d and the exterior
leaf factor is shared. Sum the joint weights over c here. Include
the lost-state charge separately in both positive estimates.

Take the eight individual ceilings and the residual ceiling at
40. At 44 sum by min(d,11) before taking nine ceilings. These
are the `dateCap` columns for all 408 rows, with their exact
checks specified by [Deep Final §5](DeepFinal.md#5-checks-and-scope).
This gives `finalDate` and the total 114961936.

## 12. Assembly and verification boundary

For fixed target the probabilities per helper of being central at
zero and four are 1/u and 1/(16u). At each later boundary the
consecutive-integer estimate gives ≤1/B. An arrival needs a
supported parent and one specific bit, hence the probability of
an arrival in a specified block is ≤4/(2B). Independence across
labels and the subset union bound give S(a,b). The retained proof
compares the event intersected with the count tests up to the point
where this spill is added. First dates are disjoint. For the
middle union outside the same tests use `MiddleBand.unrestricted`
in the namespace opened by `LargeRetained`. For the ten boundary
terms at 8 and 12 require a center, D or O at 24, of conditional
cost ≤3q/B given the earlier prefixes. For boundaries ≥16 first
require a center at turn 5,4,3 for the respective widths, of cost
≤q/512, leaving at least eleven fair turns per prescribed label.
This allows the q/512 multiplier on just the ten boundary terms,
with the other spill terms unchanged. Its weighted sum is ≤21242.

Apply `heavy_of_retained` to §10, the two bounds of §9 and §11.
The early price sum is 388974387. The retained middle sum is
9256927, and with its single spill it is ≤9278169≤9286386.
The sweep price sum is 5284316. The actual consumer
`LargePort.heavy` weakens the early allowance to 390189042,
uses the three separate sweep sums, the middle and final bounds
and the trivial full cover for the residual. This supplies
`HeavyBillParts.hH1_of_inputs` and yields

    10^6 · largeBill coreHeavy ≤ 71358/100.

For transcription, the new physical lemmas are the read-interval
transport (2), the chronological induction with named arrivals,
the selected-root induction (4)–(5), and the fixed-offset bound
(3). The finite comparisons use the previously documented integer
replays, including the joint prefix loss. Their outputs are paper
inputs until those recurrences are certified in Lean. The shared
service checks of parts of the development do not certify this
entire argument.
