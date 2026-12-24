# Counting physical schedules for the early event

**Paper argument, unrefereed.** This note gives the common bounds
for [the early sum](Uniform2754WorkerThreeEarly.md). It proves how
to replace a physical history by a sum of schedules, including the
cost of using a label more than once. Two estimates use this step.

* [Sweep](Uniform2754WorkerThreeEarlySweep.md) drops the requirement
  of an early first slot and charges all regular histories.
* [First](Uniform2754WorkerThreeEarlyFirst.md) retains the first
  slot and charges the live part of its sibling. Its §§2–8 specify
  the extra contacts and changes to the common bounds.

Here and in Sweep and First, B denotes 2048. Only the budget in
the parent note uses B for an amount of money. All positions are
modulo 2049. Dates start at zero. Use `29≤q≤73`, with widths
`u = 16, 32, 64` indexed by `k = 0, 1, 2` respectively.

## 1. Independent inputs and the target

Draw a uniform target ticket and q independent uniform labelled
helper tickets. Work with [the regular event](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ExternalEvent.lean)
and [the definitions of Direct, Valid, Immediate and First](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsRepair.lean).
The [product equivalence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsDraw.lean)
`Reentry.draw` separates each ticket into `Core k`, eleven block
words, a last column and an unused coordinate. The fibers of a
projection of a uniform finite product all have the same size.
Thus the owners are uniform on the u consecutive starting sites,
the first 44 turns are fair independent bits and the ordinary words
are independent between blocks and labels. Within a block we keep
all four digits of one word together. The final column consists
of two more fair turns and a rank of total weight 255. Use
`sample`, `drawSite` and `sameEnd` for the correspondence with
the physical paths. Section 5 describes the column sum. All the
position bounds below hold for each target path.

## 2. Positive charges and known sites

Write `w_t` for the target site and `b_t` for its turn in `{0,1}`.
A center is a helper at `w_t`. Let `C_t` mean that some center turns
away from the target or follows with rank digit at least the target
digit. Use the three sites

    A_t = w_t + 1024 + b_t
    D_t = w_t + 1024 + (1−b_t)
    O_(t+1) = w_(t+1) + 1024 + (if b_t=0 then 2 else −1).

In a sum or product let D and O also denote the corresponding
occupancy indicators. A is the other parent of `w_(t+1)`. A turn
opposite to the target from A gives an arrival. For example, doubling
`1024+b_t` and adding `1−b_t` gives `b_t` modulo 2049. There is only
one other parent since doubling is invertible modulo 2049. Likewise
the sibling has parents `w_t,D_t`. The child of the sibling that
turns the same way as the turn to the sibling has parents the
sibling and `O_(t+1)`.

**Claim 1.** On `regular`, if `C_t` is false and D and O are
unoccupied, the site

    y_t = 4w_t + 3(1−b_t)   on date T=t+2

satisfies `Joined p (46−T) T y_t` and `¬Visited p T y_t` for
`p=Event.tapes k a`. This holds even for `t=0` and `t=43`.

Indeed neither a visit to the sibling nor a `GoodSend` is possible.
Either would require D or a center resolving as in `C_t`. By
`Valid` the sibling is `Joined` with depth `45−t≥2`. Both parents
of the indicated child are unvisited, so it is unvisited and
unsent. Unfold `Joined` one step at that child. The alternative
`Sent` is false and the other alternative is the claim. This proof
uses only the slot's `Valid`, a conjunct of `regular`. It also
rules out `Immediate`, which would give a visited parent of this
child. Thus before a first slot, D or O is necessary if C fails.

Use `X(t,i,x)` for occupancy of `2^i y_t + 1024 + x` at `t+2+i`,
where `0≤x≤2^i`. Form nonnegative polynomials on these indicators
with repeated factors reduced by `X²=X`. For each unresolved slot
the charge before averaging is

    D_t + O_(t+1) + F_t(X).

A resolved slot costs one. At every physical realization satisfying
`regular` this product is at least one if the chosen F covers
the case in Claim 1. We now derive the required coverage tests.

### The two words

Use the namespace `Short2755.Primary.RootGame.Alias29.Contacts.Wave`.
For each `29 ≤ q ≤ 73` take `z = cap{q}` with the corresponding
`valid{q}` in [the wave table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29WaveNumbers.lean). The [wave checker](scripts/Uniform2754WorkerThreeEarlyWave.py)
generates naturals `u′,d′` and 44 pairs of lists `xs` satisfying

    Cyclic.good q z u′ d′ xs = true.

It checks all 46 fields of z according to
[`Wave.verify`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29WaveStats.lean), with
`work(m,h)=Σ_(i=1)^h min(m,2^i)·2^(h−i)` by the defining
recursion. The generated pair of words is checked separately.
[`Cyclic.witnessed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Uniform2754HighSourceOrbitFirstScreen.lean#L276-L289)
turns the Boolean check above into `Cyclic.Book q z u′ d′`.
This is a finite calculation on paper. A kernel replay for the
generated witnesses remains to be done.

Here is the correspondence with `Uniform2754HighSourceOrbitFirstScreen`.
Use truncated natural subtraction in the following scan. The function
`reach(z,t)` reads 12 low bits after shifting by `16(46−t)`, exactly
`bound z (46−t)`. Write `U_t=reach(u′,t)` and `D′_t=reach(d′,t)`.
The initial comparisons are `q≤U_46`, `reach(z,45)≤U_45` and
`U_45+q≤D′_45`. In each pair at `1≤t≤44` use two scans.

* Start with `n=min(2049,reach(z,t),D′_(t+1))`, offset `d=0`
  and stop `U_t`.
* Check `q≤D′_t`, then start with `n=U_t`, offset `d=D′_t+1`
  and stop `D′_t−q`.

A code `16a+h` must have `1≤h≤11`, `t+h≤45` and `1≤a`. Set
`r=min(2049−a,n+q−d)` and

    M_i=min(n, 2^i, ⌊(2^i (n+q) + 2048 r)/2049⌋),
    m=M_1 if h=11, and m=0 otherwise,     e=U_(t+h).

`M_i` is `Cyclic.width` in `HighSourceOrbitRuns`. The test is

    q Σ_(i=1)^h M_i 2^(h−i) + min(2,e) M_h
          + (e−2) (M_h−q m) < a 2^h.

The sum is `fees M 0 h` by induction on `h` with arbitrary starting
index. The other terms are `terminal q m e (M h)`, giving exactly
`quote`. Continue from `a−1` and require `n≤stop` on the empty
list. Thus induction on the list gives `scan`, the two checks give
`checks`, and the 44 pairs give `passed` from 1 to 45. The search
uses singleton steps and sometimes binary search. The checker
recomputes every field and needs no search invariant.

### From the words to a charge

For each `p : Tapes (Fin q)` put `K_46=q` and for `1≤s≤45` set

    K_s = min(reach(z,s), U_s, D′_(s+1)),

omitting the last term at 45. Then `(known p s).card ≤ K_s`.
Use [`finalSize`](../../src/Alias29ContactsCapacity.lean) 45–49 at
46. On earlier dates use [`globalCap`](../../src/Alias29WaveStats.lean)
18–19 at `46−s` and the first conjunct of
[`Cyclic.covered`](../../src/Uniform2754HighSourceOrbitFirstScreen.lean)
228–229 at the same index. For s≤44 the second conjunct at
`45−s` gives the bound D′_(s+1) since 46−(45−s)−1=s.
Both indices used for `covered` are between 1 and 45 inclusive.

### Lemma 1. A window with a supplied cap

This paper lemma is the step needed to use K. The existing
[`Wave.span`](../../src/Alias29WaveSpan.lean) 9–12 and 30–46
and [`vacancies`](../../src/Alias29WaveVacancies.lean) 10–14 use
the single word z. We give the short argument for a general
sequence of caps G on the sizes of `known p s`.

For 1≤s≤46 and a width w≥1, define

    W_G(s,w) = min(w,G_s)                                if s=46 or w>1024,
             = min(w,G_s,⌊(q+W_G(s+1,2w))/2⌋)          otherwise.

**Statement.** In `Alias29.Contacts.Wave`, take
`q : ℕ`, `p : Tapes (Fin q)`, `f : FrameOf` and `G : ℕ → ℕ`.
Assume the single cap premise

    ∀ i : ℕ, 1 ≤ i → i ≤ 46 → (known p i).card ≤ G i.

For `s h w : ℕ`, `a : ℤ`, `1 ≤ s`, `s ≤ 46` and `1 ≤ w` we have

    L(s,h,a,w) := (localKnown p f s h a (w : ℤ)).card ≤ W_G(s,w).

In the application take `G i = K_i` on 1…46, with any values
elsewhere. The inputs `z u′ d′ : ℕ`, `v : valid q z` and
`book : Cyclic.Book q z u′ d′` give the premise by the calculation
above, using `globalCap p (Fintype.card_fin q).le v`,
`Cyclic.covered p v book` and `finalSize p`.

**Proof.** Induct on 46−s, allowing h, a and w to vary.
We have L≤w by `atMost` in the same source as `span`, lines
14–29, and L≤G_s by the filter in
[`localKnown`](../../src/Alias29WaveLocal.lean) 10. This proves
both stopping cases. Otherwise w≤1024 and s<46. Apply
`localStep p f s h a (w : ℤ)` there, lines 36–55, with these
two proofs. Since `Fintype.card (Fin q) = q`, this gives

    2 L(s,h,a,w) ≤ L(s+1,h+1,2a,2w) + q.

It counts the two distinct children per site in the interval.
Each child is known at s+1 or is a `Sent` output at s. There is
at most one such output per label. This uses exactly the
[`Joined` disjunction](../../src/Alias29ContactsRepair.lean)
41–46. Applying the induction hypothesis at s+1 with h+1, 2a and
2w proves the claim by integer division. No recurrence for G
itself is needed. ∎

### Depth-eight coverage

Assume C_t, D and O all fail at `t≤35` on `regular`. Use K as
the cap sequence. By Claim 1 the root at T=t+2 is joined and
unvisited. Take the forward frame f at this root and depth
budget 46−T. At depth eight put `s=t+10`, so 10≤s≤45. The
[geometry definition](../../src/Alias29Geometry.lean) at line 7
gives `size 8 = (2 : ℤ)^8 = 256`.
Each unblocked index in [0,256) has an
[`openSite`](../../src/Alias29ContactsFrontier.lean) by `frontier`
there, lines 33–35. Choose its site y. The remaining height is
46−s, so y is [known](../../src/Alias29WaveDemand.lean) on date s.
It is in the interval defining L(s,8,0,256). Two different
indices cannot give the same site, since their distance is
between 1 and 255 and they would be congruent modulo 2049.
This is the injection used in `vacancies` lines 15–34.

Consequently the number N of unblocked indices satisfies

    N ≤ Nmax_t = W_K(s,256)
      = min(256, min_(0≤l≤min(3,46−s)) ⌊(K_(s+l)+q(2^l−1))/2^l⌋),
    c_t = 256 − Nmax_t − 2·1[t=35].

The flat expression follows by expanding the recurrence. After
l halvings the added q terms have total numerator q(2^l−1).
The intermediate width bounds can only give at least 256 after
halving. The widths before a step are 256, 512 and 1024, stopping
earlier if the date reaches 46.

**A shorter verification for these loads.** In fact the last term
of the inner minimum suffices here. Put r=min(3,46−s) and let L_i
be L(s+i,8+i,0,256·2^i). Iterating `localStep` gives

    2^r N ≤ 2^r L_0 ≤ L_r + q(2^r−1) ≤ U_(s+r) + q(2^r−1).

For the last inequality use only the first conjunct of
`Cyclic.covered` at 46−(s+r) if s+r<46. At s+r=46 use
`finalSize` to get L_r≤q. The book gives only q≤U_46. The
equality U_46=q is a separate check on the supplied data.
No comparison at an intermediate date is needed for this bound.
The
[finite check](scripts/Uniform2754WorkerThreeEarlyCheck.py)
finds K_s=U_s at all 45·46 dates across the loads. It also checks
that rounding down the last display and clipping to 256 gives
exactly W_K(s,256) in all 1,620 cases. In general the clipped
endpoint bound is **at least** W_K. Using the shortcut for c_t
therefore requires this equality check. The induction above
proves N≤W_K without that check.

For example at q=29, t=0 we have s=10 and r=3.
[EarlyWave](scripts/Uniform2754WorkerThreeEarlyWave.py) generates U at
run time by `bounds` in `book(29)`. Reading `reach(book(29)[0],13)`
gives U_13=202. The value `reach(cap(29),13)` comes directly
from the stored `cap29` field.
Thus N≤⌊(202+203)/8⌋=50 and c_0=206. With just the z word
the field at 13 is 307, giving N≤⌊(307+203)/8⌋=63 and c_0=193.

There is also a separate bound N≤K_s−1. Since q>0, `p.pos 0 s`
is visited and thus known by [`visitedJoined`](../../src/Alias29ContactsRepair.lean)
57–67. Every y in the injection is unvisited by the definition
of `openSite` at lines 11–12. Adjoining this visited site gives
N+1 distinct known sites. This argument concerns the starting
date alone. It is unnecessary here. The
[alternate check](scripts/Uniform2754WorkerThreeEarlyCheck.py)
verifies W_K(s,256)≤K_s−1 for all 45·36=1,620 instances.
Thus omitting the decrement used in the original Early calculation
preserves every c_t.

The [coverage calculation](scripts/Uniform2754WorkerThreeEarlyWave.py)
uses W_K and gives positive c_t throughout. For guard separation,
omit the two age-seven endpoints at 35. Each costs at most one
leaf. Write `w(i,x)=2^(7−i)` for an endpoint of level `0≤i≤7`
and `2^(8−i)` otherwise, and use only the retained markers X.
By [`FrameOf.covers`](../../src/Alias29ContactsUncovered.lean)
47–48, clipping to [0,256) gives exactly those lengths. Their
sum is at least c_t even with overlaps.

For the comparison in [Early](Uniform2754WorkerThreeEarly.md),
replace K **only in W** by `G_s=reach(z,s)`. The defining recursion
is then precisely `Wave.window q z (46−s) w`. The
[First](Uniform2754WorkerThreeEarlyFirst.md) Lemma 1 image bound
continues to use K at the final date. It does not use this window.

### Complete roots, t = 36,…,43

The remaining height is `h=44−t`. By `FrameOf.completeCover` every
leaf is blocked. For `2≤h≤8` use the following recursion on subtrees.
At remaining height zero put `P=0`. For a parent at age `i` and
position `x` with two children put

    P = (X(t,i,x) + P_left) (X(t,i,x+1) + P_right).

Here `x` is the parent's index in its level, the child indices are
`2x,2x+1`, and `F_t` is the root expression. Each half must either
be covered by its boundary marker or be covered further down.
Indeed the two intervals of children selected at this node have
the two indicated boundary coordinates, and a deeper marker
strictly outside a given half's boundary range cannot cover an
interior leaf of that half by `covers`. The induction begins with
the impossibility of covering a leaf by strictly later markers.
This proves the inequality on full cover. At `t=43` use only
`X(43,0,1−b_43)`, the far endpoint. Both endpoints are required
at height one and this choice avoids the guard.

To price the recursion, let `Φ_r` replace a monomial on `k`
distinct sites by `(r/B)^k`. It is a positive linear functional
on the reduced monomials. It does not assert independent physical
marker events. A term from each subtree uses at most one marker
on each exterior boundary. This follows by induction. Selecting
the current boundary ends the recursion on that side. Selecting
the child instead inherits only its exterior marker there. The
two sides can have only the middle boundary in common, and then
the ages must match. Thus products of the two prices must be
multiplied by `B/r` precisely on an equal pair of nonempty inner
boundary ages.

In particular for p=r/B, an upper bound V for one subtree gives
the next bound `p²+2pV+V²/p`. Start at zero and use h iterations.
For the single far endpoint the bound is p.

## 3. Schedules and separation

Condition on the target path and on the set of initial center labels.
The mass of a particular such set of size c is `(u−1)^(q−c)/u^q`.
The other labels start independently on the remaining u−1 owners.

1. For every initial center record its consecutive run. For each
   arrival record A on its date, the bit to the center and the
   ensuing run. A run either ends by divergence at a turn `d<44`
   (an exit at `v=d+1` with site `w_v±1`) or survives as a center
   at 44. Every prescribed bit has weight `1/2`. Within a date
   order the `m` arriving labels with weight `1/m!`.
2. Given the runs and rank tests, take no witness when `C_t` holds.
   When it fails, choose a monomial of `D_t+O_(t+1)+F_t` with
   its coefficient, and request a contact for each distinct site
   in that monomial. Call the sum at this slot a root. Only one
   of its three alternatives can occur in a monomial.
3. For the guard keep the surviving centers and choose at most
   four distinct noncenters at 44 witnessing the remaining guard
   bits. Order these with weight `1/h!` for `h` noncenters.
   Alternatively the guard may be dropped at a fixed terminal
   count as specified in §5.

Every physical realization of `regular` has such a record using
all its actual runs, including those irrelevant to a later rank
test. For each ordered arrival list the permutations of its actual
members cancel the factorial. The same holds for any chosen set
of guard witnesses. By §2 the monomial sum at an unresolved slot
is at least one, and every occupied site in a chosen monomial
has an actual witness. Forgetting exclusions of other visits and
arrivals gives a sum of nonnegative weights which dominates the
event indicator. We can therefore work with formal schedules and
their assignments, never conditioning on the absence of an
unspecified future visit.

### Simultaneous contacts
 In the nine-turn frame at a destination date, write
`u` for the suffix of target bits, padded on the left with zeroes
for short prefixes. After subtracting 1024, the A,D positions
are `u,u+1` in some order and O is `u+2` or `u−1` according
as `u` is even or odd. For `n=s−t=2,…,9` a set of X positions
at date `s` from slot `t` has coordinates

    4L floor(u/(4L)) + 3pL + [0,L],
    L = 2^(n−2),    p = 1−b_t.

This is the exterior quarter of the half opposite the target.
All younger X sets are in the target half of this block including
its boundary. For `n=2` the displayed interval is disjoint from
the three positions A,D,O by the four residues of `u` modulo four.
For `n>2` use the same half containment. This proves that positive
requirements at a fixed date can use distinct labels, except for
repeated A or guard slots where distinctness is part of the list.
An exit at distance one and a continuing center cannot supply
a simultaneous contact. The calculation `check_sites` in the
[word checker](scripts/Uniform2754WorkerThreeEarlyWords.py)
tests these inequalities.

At 44 useful noncenters have offsets `J={±512,±513,±1024}`
by §5. The O site has offset `±1023`. The sole possible
X overlaps with `J` occur at age seven endpoints of slot 35,
removed in §2. For a date-45 X position having coordinate `z`
after subtracting 1024, its two possible parent offsets at 44 are

    1025 · (1024+z−u+(u mod 2)−b) mod 2049,    b=0,1.

Both avoid `J∪{0,±1023}` at the retained positions, checked by
`check_sites` for every suffix. Thus prescribing a bit to reach
45 never consumes a column of a tested guard label. An exit at
44 also cannot be such a parent since one more turn would reach
only an offset of absolute value at most three. A label leaving
the center within a block cannot reach A again in that block.
Its small nonzero displacement can at most double and change by
one per turn. Two separate runs in a block consequently never
use the same label's word. A run spanning two blocks uses
independent words there.

These records work for all regular histories. When we keep the first
slot we also record the selected positions there. [First](Uniform2754WorkerThreeEarlyFirst.md)
§§2–4 deals with their simultaneous contacts and any required change
to the arrival weights.

### Fresh labels and caps

1. For `u·2^s≤1024` no A, D, O or X contact can occur. In the
   initial frame such a position has representative
   `2^s w_0+1024+z` with `0≤z≤2^s`, in `[1024,2048]` since `w_0<u`.
   Every helper position lies below `u·2^s`. The support thus
   starts at date 7, 6 or 5 for widths 16, 32 or 64 respectively.
   The same assertion holds with any earlier read removed.
2. Without conditioning on an initial set, the owner and bits
   through `s` give a uniform choice in a consecutive interval of
   length `u·2^s` before reduction. At 4 each center has probability
   `1/(16u)`. From the first supported date the interval length
   is a multiple of `B`, so the mass at a residue is at most
   `⌈u·2^s/2049⌉/(u·2^s) ≤ 1/B`. Each A arrival also requires a
   prescribed next bit, so a specified label arrives with
   probability at most `1/1024` in a given four-turn block. It
   cannot arrive twice there by the displacement bound.
3. Conditioned on an off-center owner, remove a consecutive
   interval of length `n=2^s` from the full interval. This removes
   at least `⌊n/2049⌋` copies of each residue. For supported dates
   put

        L_s = max(q, q B (⌈un/2049⌉−⌊n/2049⌋) / ((u−1)n)).

   This rational bounds, in numerator units, a sum over all q
   labels of the fresh cost or a base of one for released labels.
   It also applies to the noncenter guard slots at 44. Remaining
   short-lag excesses are handled below. Put `L_s=0` on the
   unsupported prefix.

Use temporary limits on initial centers, centers at 4, centers at
8,12,…,44 and arrivals per block, respectively. They are
`(29,15,12,14)` in Sweep and `(33,18,12,14)` in First.
With these limits denoted by `(a,b,c,m)`, the cost of disregarding
all draws outside them is at most

    binom(q,a+1)/u^(a+1) + binom(q,b+1)/(16u)^(b+1)
      + 10 binom(q,c+1)/B^(c+1) + 11 binom(q,m+1)/1024^(m+1).

Apply the union bound to subsets of labels, independent given the
target, for each date or block in question. Pay this once per row.
The low-load proof removes a compulsory arrival from an ordinary
list only after this truncation.

**Claim 2.** For a retained schedule and a block with `c` centers
entering, `m` arrivals and `h` centers leaving the block still
on the target, exactly `c+m−h` runs exit in that block. Count
the runs entering and starting in the block. Each has exactly
one of the two outcomes. An arrival on the last turn is included
in `m` and contributes to `h` immediately.

## 4. Paying for label reuse

Fix the target path, the runs, an exit bracket as specified in Sweep or First, the run
rank outcomes and, for now, the requested monomials and guard
positions. Order all A, D, O, X and noncenter guard slots by date
with a fixed order on ties. For each label keep either its initial
off-center condition, the end of its last prescription (date,
position and source), or the fact that its run continues to the
guard. An initial center starts with its prescribed run. Require
strictly increasing dates between the last prescription and a new
contact on that label. Earlier end dates than the most recently
processed date on a different label are allowed. A label with
a continuing prescription cannot be used in the meantime. Keep D and O sources individually.

At positive lag `d` from a previously prescribed site, the basic
1 covers the full transition for `d≥11` by the same consecutive
interval calculation. At shorter lags there is at most one path
to a specified site, of probability `2^(−d)`. Its excess in
numerator units is bounded by

    δ(x,z) = 2^(11−d)−1   for 1≤d≤10 and z reachable from x,
             0            otherwise.

Any subsequent run bits prescribed at the new contact are priced
separately. For an exit use the following uniform bounds directly.
For a released D, O or X keep the excess as an edge to the new
contact, called its head.

### Possible edges

For a destination at date `s` in A,D,O,X the representative in the
nine-turn frame lies in `[1024,1536]`. If a candidate earlier root
at `t` lies in the same nine turns, a source at lag `d` has
coordinate `1024+x` with `0≤x≤2^(9−d)` in that frame. Its
successors are in

    2^d x − 2^(d−1) + [0,2^d) ⊆ [−256,767].

These miss the destination band modulo 2049. The corresponding
exit successors for lag at most nine are in `[−512,1023]`.
Shorter starting frames give subsets of the same bounds. Thus

* A root can contribute only if `s−t≥10`. D can have lag 10
  and O lags 9 and 10. Their excesses before weighting sum to
  at most `1+3+1=5` over all roots. Their actual
  support depends on the width. Discard forbidden edges before
  enlarging root prices.
* An exit can contribute only at lag 10 and hence from `s=11`
  onwards. Use the exit limit of the source block. Since `s≤45`,
  the source turns are at most 34.
* At a noncenter guard destination at 44, the distance from the
  target is at least 512. The possible D lags are 9,10 and O lags 8,9,10. Their excesses
  sum to at most `3+1+7+3+1=15`. Exit lags 9 and 10 come from
  turns 34 and 33 in one block. Their combined excess is at most
  `3e` if that block has limit e. For X with `n=44−t≤8` the displacement is at most
  `2^n+2^(d−1)≤288`, since `d≤n−2`. Thus a root contributing
  to the guard must have `44−t≥9`.

In particular no root from slots 36 through 43 contributes an
outgoing edge. A root contributing to a later root's monomial
always has strictly earlier slot index, since its destination
within that later monomial is at most nine dates after the
later slot. These restrictions apply **before** any relaxation
of the assignment sum.

### Matching sum

For the guard, use a frame based at the target parent of a D
contact at lag d. After d turns the added coordinate from that
contact lies in `[−2^(d−1),3·2^(d−1))`.
Subtracting the target suffix of length d gives magnitude at most
`3·2^(d−1)`. For O the displacement before evolution is
`1024−1` or `1024+2`, giving magnitude at most `5·2^(d−1)`.
These are below 512 through d=8 and 7 respectively. An exit at
distance one gives displacement at most `2^(d+1)−1`, below 512
through d=8. These bounds concern residues, so any representative
of smaller magnitude suffices.

Ignore the run bit weights momentarily. For an ordinary contact at
a supported date s take base `L_s` plus the allowed exit count of
the source block at lag ten, if that source exists. Assign zero on the
unsupported prefix. For a guard contact take base `L_44+3e`.
Here the last relevant source block has limit e in both estimates.
First accounts for extra exits from compulsory contacts separately.
The assignment sum is bounded by the sum over directed matchings on
the ordered contacts of the following products. Each head pays
`δ/B` from its tail and each other contact its base divided by B.
Each D, O or X contact can be a tail at most once and each contact
a head at most once. A head can subsequently be a tail.

For the proof expand each step from a last D, O or X record into
the part capped at `1/B` and its nonnegative excess, storing the
edge only in the latter part. A source must still be that label's
last record. It can supply such an edge just once. At fixed
matching use backward induction on the suffix of assignments for
**every feasible prefix**. At a nonhead, the induction bound
on the suffix is uniform over the chosen label, and the sum of
the remaining one-step probabilities is at most the base divided
by `B`, including the exit allowances. In particular if this
nonhead is the tail of a later edge, its label is already in
the sum over all q labels in `L_s`. At the head the tail fixes
that same label, so no further label factor enters. The edge
pays the excess, at most `δ/B`. The capped part for this
label belongs to the term with no incoming edge there. Each
step uses only the unexposed bits after its own record. This proves
the claimed bound after summing the matching choices. This is the
reason one may keep D and O as donors alongside X. Charging their
full excess into the base as well would be unnecessary.

The same induction works with an added list of contacts if we
preserve simultaneous distinctness and use each record once. First
§§3–6 gives the necessary changes, including the reduction in the
number of available labels inside that list.

## 5. Final column and ordinary words

By `PhysicalRanks.cardColumn` there are 1020 columns. Use
`Reentry.draw` and `sameEnd` in `Alias29ContactsDraw` for the
product draw. Given sites through 44, ranks in the earlier eleven
blocks and all other coordinates of this product, the column
coordinate retains its uniform counting law. A later prescribed
bit for a helper outside the tested list does not alter this
column sum. If the geometry of the schedule uses target turns
after 44, first obtain a position bound uniform in that column
for each offset list. Then multiply by the test and average.

Translate the target site to 0. Translating all sites at 44 by
`−x` translates mid and opposite by `−2x` and the leaves by
`−4x`, preserving each equality and the `Pair` test. Rank tests
are unchanged. Thus `C(c,h,x)=C(c,h,0)`. Any affecting helper
has a common two-step descendant with the target by
`Contacts.affectsTouch`. At target zero its offset u satisfies
`4u+i≡j mod 2049` with `0≤i,j≤3`. Exactly the offsets in
`J∪{0}` satisfy this, by the congruence or enumeration of all
2049 sites.

For helper end a and target end b let M be the mask with bit
positions 0,1,2,3 testing respectively

    GuardS a b,
    GuardT a b,
    GuardR a b ∨ GuardX a b false,
    GuardR a b ∨ GuardX a b true.

The union over helpers equals 15 iff `Guard` holds. Indeed either
some helper supplies R or both X tests have witnesses. The latter
witnesses need not be the same helper. This is the last disjunction
in [the guard definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsGuard.lean#L153-L155). The first two bits
are exactly its first two conjuncts.

For each fixed target column b define arrays `I_b(m)` counting
one column at zero with mask m, and `O_b(m)` counting one pair
of offset in J and column with mask m. The sums are 1020 and
6120. For a count vector v set

    step(v,W)[z] = Σ_(i,j : i OR j = z) v[i] W[j].

Let `e0` put one at mask 0 and zero elsewhere. Iterate step
c times with `I_b` and then h times with `O_b` from e0. Sum
coordinate 15 over b to obtain `D(c,h)`. By induction on the
number of positions, appending one ordered choice multiplies its
count by the new multiplicity and takes the union of the masks.
Thus the recurrence counts exactly the ordered tuples above.

For the application keep all centers and select at most four
distinct other helpers witnessing missing bits. The ordered
representations of a selected set cancel `h!` even when offsets
repeat, since labels are distinct. The independent column average
has denominator `1020^(1+c+h)`. The positional argument supplies
`(g/B)^h` for each prescribed list of offsets. Summation over
the offsets is already in D. At a fixed terminal count the
unrestricted continuation gives the alternative 1. This gives the terminal vector

    Z_g(c) = min(1, Σ_(h=0)^4 D(c,h) (g/B)^h / (1020^(1+c+h) h!)).

The routine `union_counts` iterates this rule with the
[alphabet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Alphabet.lean). Thus a common upper rate
g for each noncenter offset suffices. The sum already includes
the choice from the six offsets.

### Run polynomials

Write R_s for the nonnegative price of an unresolved slot after
eliminating its contacts. For a run schedule the charge at slot `s` is

    1 + (R_s−1) 1[no center resolves at s].

This identity is used after the positive position bound. Expand
over masks `S` of nonresolving slots within each block of four.
For a mask the multiplier is `∏_(d∈S) (R_(s₀+d)−1)` at block
start `s₀`. All signed arithmetic is exact. In particular no
probability upper bound is substituted in a negative term.

Use the rank books of [the path model](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Paths.lean) with sizes 255, 255, 1445 and
2025 on blocks 0, 1, 2–7 and 8–10 respectively. For a fixed
target word let `L(S)` count helper words with digit strictly
smaller than the target on all positions of `S`, with multiplicity.
Write `n` for the book size and use formal variables `z` for an
exit and `w` for survival. A run present from local position `l`
has polynomial

    U_l(z,w) = (z Σ_(l≤d<4, d∉S) 2^(3+l−d) L(S∩[l,d))
                     + w 2^l L(S∩[l,4))) / (16 n).

The first divergence `d` requires the `d−l` earlier matching bits
and one different bit. It cannot lie on `S`. Only the earlier
positions in `S` require strict losses on the same word. A run
matching all remaining bits supplies the survivor term. Thus
`U_4=w`. The independence facts in §3 justify multiplying these
expressions conditional on the target word, even if a label
returns in a later block.

For `c` entering centers define

    A(z,w) = Σ_(d=0)^3 P_(s₀+d) U_(d+1)(z,w)/(2B),
    V_c(z,w) = U_0(z,w)^c · Σ_(m=0)^14 A(z,w)^m/m!.

The extra half is the bit from A into the center. The multinomial
coefficient supplies the per-date factorials of §3. Average over
the true target word and sum over masks with the multipliers above.
The coefficient of `w^h` summed over `z` degrees through a limit
`l` is the transfer from `c` to `h` under that exit restriction.
Keep the permanent center caps at both ends. Without a local exit
restriction evaluate at `z=1`. This entire matrix is nonnegative
by the original product of charges at fixed rank outcomes.

Sweep uses this expression after a common rate increase in each
block. First §8 recovers the exact mask of unresolved slots and
allows one modified slot. Both methods keep the same target word
for all tests within a block.
