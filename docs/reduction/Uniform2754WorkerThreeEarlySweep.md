# Bounding all regular histories for loads 46 through 73

**Paper argument, unrefereed.** [The early sum](Uniform2754WorkerThreeEarly.md)
uses this estimate for 78 width and load pairs. The computation is
in [Sweep](scripts/Uniform2754WorkerThreeEarlySweep.py) and
[Rates](scripts/Uniform2754WorkerThreeEarlyRates.py). We use the
notation and lemmas in [Sites](Uniform2754WorkerThreeEarlySites.md),
including B = 2048. The same incoming sums and elimination argument
also apply with the separate price vectors of
[First](Uniform2754WorkerThreeEarlyFirst.md).

## 1. Statement

For each supported width u and load q in this range, the probability
of `Event.regular` under the uniform ticket draw is at most the rational
`R⁺(u,q)` defined in §5. In particular this covers the union of the
26 events `deepAt j` with j below 26. The proof uses no comparison of
one load with another.

The key issue is the cost of a label returning to a later slot.
Summing the price of every possible return at every destination
would count even the source sites a given monomial never uses.
Section 4 instead bounds the price of the monomials containing a
prescribed set of source sites. This allows a single elimination
in increasing slot order, even when a label returns more than once.

## 2. Charge at a slot

Use C, A, D, O, X and the retained outer-child markers of Sites §2.
For `t≤35` let `c_t` be the occupied length requirement there.
Give marker x at age i the depth-eight length `w(i,x)`.
For a load choose the integer degree

    d=4 for 46–51,     d=3 for 52–60,     d=2 for 61–73.

For c_t>0 at a slot without a resolving center use the
nonnegative polynomial

    Q_t = D_t + O_(t+1) + Σ_(w=128) X + Z^d / c_t^d,
    Z = Σ_(w<128) w X.

A singleton suffices when any of the first five indicators is
one. Otherwise `Z≥c_t`, and the last term suffices for all three
choices of `d`. Products are reduced by `X²=X`. We may instead
replace the entire polynomial by 1, dropping the slot and all
its contacts. The choice below depends only on width, load,
peak bracket and date. When the optional `--wave-window` comparison
gives c_t=0, take this constant choice immediately. It has
H_t=1 and a zero outgoing vector in §4. The last eight slots
still use the complete-cover alternatives of Sites §2.

## 3. Schedules for the three widths

Use Sites §§3–4. In units of 1/B the base numerator at a supported
date s before exit allowances is

    L_s = max(q, q B (⌈un/2049⌉−⌊n/2049⌋) / ((u−1)n)),    n=2^s.

For `u·2^s≤1024` use `L_s=0` and discard the impossible contacts.
The guard uses `L_44`. Initial centers and arrivals obey the
truncations in Sites §3.

Keep the permanent center limits 29, 15, 12 at the start, at 4
and at 8,12,…,44, and at most 14 arrivals per block. The independent
label subset union bound at a fixed target gives a single spill

    binom(q,30)/u^30 + binom(q,16)/(16u)^16
      + 10 binom(q,13)/B^13 + 11 binom(q,15)/1024^15.

For block `i` write `E_i=c+m−h` for the actual exits among `c`
entering centers and `m` arrivals leaving `h` survivors. This
is the counting identity of Sites Claim 2. Let `a=2` at width 16
and `a=0` otherwise. Use the first bracket `e` from
`1,2,3,5,8,13,20,29` such that

    E_0 ≤ e+a,        E_i ≤ e for 1≤i≤8.

The initial bracket is wider because more labels start together
at width 16. The final bracket covers all retained schedules since
block zero has no arrivals and every other block has at most
`15+14` runs. Blocks 9 and 10 are unrestricted apart from the
permanent limits. This choice is made entirely from the runs.

## 4. A forward recurrence for charges and donor weights

The denominator for a contact rate is `B`. The fixed denominator
for a selection factor is `D₀=2^23`. Let `P_s` be the numerator
for ordinary arrivals, D, O and X at date `s`, and `P_G` the
separate numerator for selected noncenter guard slots at 44.

### Selecting sites from one root

For `t≤35` we will know `P_t,…,P_(t+9)` at the time we price
this root. Put `r=max_(t≤s≤t+9) P_s` and `c=c_t`. Use the positive
functional `Φ_r` that gives a reduced monomial with `k` distinct
sites the value `(r/B)^k`. A separate copy of the marker variables
is used for this calculation. Include the two omitted
endpoints for this upper estimate. Any deleted edge or site can
only decrease the sum. Write

    M_j = B^j Φ_r(Z^j),       Y = r B^(d−1) c^d,
    N = 5Y + M_d,            H = N/(B c)^d.

If `H≥1` take the constant choice `H_t=1` and `A_t(w)=0` for all
weights. In the other case take `H_t=H`. We construct integers
`A_t(w)` such that for every prescribed set J of distinct outgoing
sites the terms of the chosen polynomial using all of J satisfy

    Φ_r(Q_t[J]) ≤ H_t ∏_(x∈J) (A_t(w(x))/D₀).

Use the index 128 also for D and O. A singleton outside the power
needs only `A_t(128)=⌈D₀Y/N⌉`. It cannot coexist with any other
selected site. For the other sites put `V_J=B^d Φ_r((Z^d)[J])`.
Use both endpoints and all interior indices at each age 0…7. For one selected weight
write `V_w`. The following finite maxima and integer inequalities
suffice for all selections.

    R_k = max_(|J|=k) V_J / ∏_(w∈J) V_w,       1≤k≤d,
    h^k N ≥ R_k (D₀ M_d)^k,                    1≤k≤d,
    A_t(w) = ⌈h V_w / M_d⌉                      for w<128.

Indeed `N ∏ A_t(w) ≥ N(h/M_d)^k ∏ V_w ≥ D₀^k V_J`.
Larger sets have zero weight, and the empty selection is bounded
by the unselected price. All denominators are positive. The
calculation uses 35, 118 or 321 admissible nonempty multisets at
degrees 2, 3 or 4. `Rates.ratios` checks the moments and the
selected numerators independently of `c`. `Rates.selection`
checks every order and the final rounding for each use.

For the first calculation start with moments `1,0,…,0`. For each
site of weight w smaller than 128 apply the update in descending
order of k from d through 1,

    M_k ← M_k + Σ_(i=1)^k binom(k,i) r w^i B^(i−1) M_(k−i).

This expands the new kth power and reduces every positive power
of its new indicator to the indicator itself. Undoing these
triangular updates in ascending order removes designated sites.
Reintroducing them using only the increments computes `V_J`. For an independent check let `k=|J|`
and `W_i` be the sum of `w^i` over the remaining smaller sites.
Put

    a=r W_1,    b=r(B−r) W_2,    f=r(B−r)(B−2r) W_3,
    g=r(B−r)(B²−6r(B−r)) W_4.
    F_2(x)=x²+b,     F_3(x)=x³+3xb+f,
    F_4(x)=x⁴+6x²b+3b²+4xf+g.

Then the second computation uses

    V_J = (r/B)^k Σ_(I⊆J) (−1)^(k−|I|) F_d(a+B Σ_(w∈I) w).

To see this, treat the variables for `Φ_r` as independent Bernoulli
variables of mean `r/B`. For a single weight, the mean of `BwX`
is `rw` and its centered moments of orders 2 and 3 are its
contributions to `b,f`. Its fourth centered moment less three
times its squared variance is its contribution to `g`. These
quantities add over the independent sites by expansion and
zero centered means. Translation gives the three displayed
polynomials. Taking the mixed difference at zero and one on the
designated sites keeps exactly terms containing all of them.
Their factors of `r/B` give the prefactor. This calculation only
evaluates the formal monomial functional. Physical label reuse
is handled by the matching bound below.

### Incoming costs

For a fixed destination date `s` let `T_s` be the maximum sum of
X contributions in the units before dividing by `D₀`. Use **the vector of the source root** for each lag.
For ordinary destinations use lags `n=10,…,min(19,s)`. For the
guard `s=44` include `n=9` as well and denote the result by `T_G`.
For a source root `t=s−n` sum over contact lags `l=1,…,10`
such that `i=n−l−2` lies in `0,…,7`. For every `0≤x≤2^i` add

    (2^(11−l)−1) A_t(w(i,x))

to each residue of `x·2^l−2^(l−1)+[0,2^l)` modulo 2049. Call the
resulting vector `J_n`. For the ordinary calculation start with
zero on `z=1024,…,1536`. For the guard start on `z=512,…,2048`
with `max(J_9[z],J_9[(z−384) mod 2049])`. The 384 is `3·2^7`
from the two possible orientations. For `n≥10` extend a suffix
by one older bit and let `b` be its new `n−9` bit number.
At `(b,z)` add

    J_n[(512b + z − 3·1[b<2^(n−10)]·2^(n−2)) mod 2049]

to the previous entry at `(b mod 2^(n−10), z)`. Take the maximum
of the final array. To see why this works, use coordinates relative to
`2^n w_t` at a fixed lag. The descendants of marker x are precisely

    3(1−b_t)·2^(n−2) + x·2^l − 2^(l−1) + [0,2^l).

The term involving 3 comes from the outer child and doubling 1024
l times gives the negative shift. The guard offset plus the
last nine target bits lies in [512,2048] after choosing a residue
representative. Sites §3 gives [1024,1536] for ordinary contacts
in this same frame. Extending it by the older bits b adds 512b
to the coordinate and gives `1−b_t=1[b<2^(n−10)]` when n≥10.
This is the same target suffix across all lags. If there are no eligible ordinary
lags the maximum is zero.

Write `A_t^*=A_t(128)` and extend by zero at negative dates.
For `s=0,…,45` put `P_s=0` on the unsupported prefix and otherwise

    P_s = ⌈L_s + e·1[s≥11] + a·1[11≤s≤14]
             + (T_s + 4A*_(s−10) + A*_(s−11))/D₀⌉.
    P_G = ⌈L_44 + 3e + (T_G + 10A*_35 + 4A*_34 + A*_33)/D₀⌉.

For an ordinary destination D at lag ten adds 1 and O at lag nine
adds 3 from the same root `s−10`. O at lag ten adds 1 from
`s−11`. The exit at lag ten was caused by turn `s−11`, hence
the wider allowance only for `11≤s≤14`. At the guard the D lags
9 and 10 add 3 and 1 from slots 35 and 34. O lags 8, 9 and 10 add
7, 3 and 1 from 35, 34 and 33. Guard exits have lags 9 and 10,
with turns 34 and 33 in one bracketed block, hence at most `3e`.
These are the only possible short-lag excesses by Sites §4.

In particular the formula for `P_s` uses only roots through
`s−10`, each priced through date at most `s−1`. After computing
`P_s` price root `s−9` if `9≤s≤44`. The separate guard can wait
until the end since it never contributes to an ordinary rate.
This proves by induction that every input to a price is available
without an implicit fixed point. The script checks the required
ranges `0<r<B` at the selections and `0<P_G<B`.

### Lemma 1. Deterministic dates and oldest-first elimination

**Statement.** Fix `u,q,e`. Compute all the entries above for
*every* candidate slot, independently of the physical draw. Fix
any target, a retained formal run schedule in the bracket, any
center tests and any guard witness offsets. Let `I` be any set
of unresolved roots through 35 and let `Y` consist of the other
required contacts, including one fixed monomial at each later
unresolved slot. Each contact in `Y` has a date or is a tested
noncenter guard witness. No member of `Y` has outgoing excess.
Unreachable contacts and edges may first be removed. Use the
base numerator `b(y)` from §3 and the exit allowances of §4
before X, D or O increases. Thus for an ordinary supported site
it is `L_s + e·1[s≥11] + a·1[11≤s≤14]` and for a guard witness
it is `L_44+3e`.

Choose a monomial at each `t∈I`. On their sites and `Y` sum
over directed matchings as in Sites §4. Each site has at most
one incoming and one outgoing edge, and may have both. Only a
chosen root site may supply an edge. A head pays `δ/B` from its
tail, a nonhead pays `b(y)/B`. For each root multiply by the
coefficient of its monomial and sum over all choices. Then this
entire nonnegative sum is at most

    (∏_(t∈I) H_t) · ∏_(y∈Y) (P(y)/B),

where `P(y)=P_s` at date `s`
and `P(y)=P_G` at a guard witness. The same bound holds for the
physical assignment sum with run bit and rank factors removed,
by the matching expansion of Sites §4. This includes all chains
of successive uses of a label. No distribution conditional on
an earlier contact or on a selected donor is used.

**Proof.** Write `δ(x,y)=0` for an ineligible edge, otherwise
`δ(x,y)=2^(11−l)−1` for contact lag `l`. Regard every possible
site as indexed by its source slot and position. At a fixed
destination define the deterministic amount

    Δ_t(y) = Σ_(x in the site list of t) δ(x,y) A_t(w(x))/D₀.

This list may include mutually exclusive alternatives. The
calculation of `T_s`, D and O and their guard variants gives

    b(y) + Σ_(0≤t≤35) Δ_t(y) ≤ P(y)

for every supported ordinary position and guard position. Indeed
the target suffix and position pick a single entry of the array
whose maximum was used, and the extra D and O terms include every
eligible source. Impossible sites on the unsupported prefix have
been deleted. For any ordinary site of source root `v`, its date
is at most `v+9`. A possible incoming edge from root `t` requires
a date at least `t+10`. Thus `t<v`. In particular no pair of sites
in one root can be connected. The guard exception at lag nine
is only for a destination in `Y`. These facts give both the
order of elimination and the forward construction of its bounds.

Eliminate the roots in `I` in increasing order. After eliminating
a prefix `E` the inductive upper bound consists of
`∏_(t∈E) H_t` times the same matching sum on the remaining
variables, with **every nonhead** now priced at

    (b(y) + Σ_(t∈E) Δ_t(y))/B.

This holds for the empty prefix. Let `v` be the next root. Fix
all monomials outside `v` and a residual matching on their sites
and `Y`. Sites of `v` cannot be heads of this residual matching
or receive any edge from the remaining variables. Their current
numerators are at most `P_s≤r_v`, with `r_v` taken over just
`v,…,v+9`. Now fix all edges out of `v`. Their distinct tails
form a set `J`. Their distinct destinations form a subset of the
residual nonheads. The sum over compatible monomials of `v`,
including the acquisition of every one of their sites, is at most

    Φ_(r_v)(Q_v[J]) ≤ H_v ∏_(x∈J) (A_v(w(x))/D₀).

A constant choice has no possible outgoing edge and contributes
one. Otherwise this is the selection bound above, applied before
summing the possible edge sets. For each selected destination the
edge factor is still `δ(x,y)/B`. Drop the distinct-tail constraint
*after* the bound and allow each residual nonhead to choose
independently between its current base and any such incoming
term. By distributivity this adds exactly `Δ_v(y)/B` to that
base. Residual heads keep their edge factors. In particular an
increased destination with an outgoing edge of its own keeps its
new acquisition price as well as that edge. This proves the
induction step for the fixed residual matching, hence for its sum.
When no early root remains there are no edges and every remaining
base is bounded by `P(y)`. This proves the statement.

All precomputed vectors are allowed even for slots later found
resolved. Adding those candidates to the sum of incoming bounds
is safe by nonnegativity. The schedule and the rank result merely
specify which subset of the lemma is used. This is why the
order of computing the prices does not reveal information about
earlier physical choices.

### Evaluating the incoming maxima

`Rates.graph` merges states only when the full list of linear
forms in the successive donor vectors agrees. `Rates.columns`
generates the entries with each of the eight unit vectors, comparing
`fanout` and `inverse_fanout` on all 2049 residues. They and
`roll` are in Rates. A guard state
initially stores the pair of forms at lag nine, taking their maximum
only when numerical donor weights are supplied. An ordinary state
starts with zero. For each new lag the pair made of the previous
state number and new form number is encoded as `2049i+j`. There
are at most 2049 distinct forms at a lag. Thus equality of codes
is equality of pairs. Applying `roll` with previous numbers times
2049 and the new numbers effects exactly the stated suffix update.
Induction proves that evaluating the resulting list of pairs
recovers every value needed for the maximum. Repeated copies
cannot affect that maximum. `check_transfers` also compares all
dates and the guard with unmerged arrays at three actual triples.

## 5. Finish and rounding

For each of slots `36,…,43` use Lemma 1 with all possible
monomials of this slot included in `Y` in turn. Use
`p=max_(t+2≤s≤45) P_s / B` for its X markers. By Sites §2 two
children of a split can share at most one deeper marker along
their common boundary. A term using the current marker on one
side shares no site with descendants on the other. Thus, starting
from `V_0=0` and using the same positive p throughout the root,
the following scalar recurrence bounds the complete-cover price.

    V_(i+1) = p² + 2p V_i + V_i²/p.

The last factor `1/p` allows one shared site on every pair of
recursive terms, which is an upper bound since `0<p≤1`.
Set `H_t=(P_t+P_(t+1))/B + V_(44−t)` through 42 and use the same
sum with `p` in place of V at 43 for the single far endpoint.
All slot charges `H_t` are rounded upwards to the `2^−112` grid.

An ordinary arrival at `s` costs `P_s/B` and its required next bit
costs one half. Within a block replace every positive arrival
numerator by the largest in the block, keeping the zero entries
zero. This is done in the nonnegative schedule sum, before any
signed rank expansion. The resulting matrices count a fixed
superset of terms with the same weights in the two contractions
for a bracket. For each unresolved slot use its rounded charge,
for every other slot use one. The guard continuation at terminal
count `h` remains

    min(1, Σ_(j=0)^4 G(h,j) (P_G/B)^j / j!).

Here `G(h,j)=D(h,j)/1020^(1+h+j)` in Sites §5. The guard offsets are summed and the
columns averaged. The choice to drop the guard is fixed at this
terminal count. The pointwise offset bound in Lemma 1 is uniform
in the target column.

### Rank evaluation

Use Sites §5 with the same 11 block books. The following explains
the faster computation in `Sweep.coefficients` and `Sweep.layers`.
For a mask of positions without a resolving center expand the
product of `1+(H_t−1)·1[no resolving center at t]`. At fixed
target word write `x+yw` for the numerator of the entering run
polynomial `U_0(1,w)` of Sites §5, and `a′+b′w` for the sum of
the corresponding numerators `U_(l+1)(1,w)` over supported
arrival turns `l`. All have denominator `D=16n` for book size n.
The mask forces strict rank losses along a matching run and
excludes an exit at a masked turn, all on the same word. Since
a helper cannot contribute two runs in the block, the product
at fixed target uses independent helper words.

For `c` entering runs, `m` arrivals and `h` survivors precompute
the sum over target words with multiplicities of

    [w^h] (x+yw)^c (a′+b′w)^m.

The factor restoring denominators and averaging is

    1/(n D^c) · (Pmax/(2 B D))^m / m!.

The book and support pairs are `(0,0)`, `(1,8)`, `(1,12)`,
`(1,14)`, `(2,15)` and `(3,15)`, encoding the four turns by
low-to-high bits. Use `m=0` for no support and `m=0,…,14`
otherwise. At an exit cap L include exactly the terms with

    max(0,h−c) ≤ m ≤ min(order,L+h−c).

This is just `0≤c+m−h≤L`. Sum over
masks with their signed factors using exact integers. The result
is nonnegative by the original unexpanded sum.

### Peak brackets

Start at mass `binom(q,c)(u−1)^(q−c)/u^q` for `c≤29`. Write
`W_e(l)` for the total using bracket e prices and limits l in
blocks 1–8, `l+a` in block 0, and the permanent limits throughout.
Let `e′` be the preceding bracket. The bound is

    R(u,q) = spill(u,q) + Σ_e (W_e(e) − W_e(e′)),

using zero for the entire second term in the first bracket.
The same nonnegative schedule expansion is used in each pair.
In particular root choices, date prices, block maxima, rounded
charges and guard values are unchanged. The subtraction therefore
selects a literal subset difference. It never subtracts a bound
computed in another price class. As in Sites §5 contract backwards,
rounding the terminal vector and every matrix action up for an
added term and down for a subtracted term on the `2^−176` grid.
Write `R⁺` for the resulting upper rational. Nonnegativity of the matrices makes each
step monotone, so this bounds the retained schedules from above.
Adding the spill proves §1. The parent note multiplies the result
by the original weight of this load and rounds up once.
