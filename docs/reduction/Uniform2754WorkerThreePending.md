# Projecting the pinned event onto actual window histories

**Paper result for [item 3](CandidateObligations.md).** The projection
below is an equality before pricing. It handles every first date
1 ≤ j ≤ 27 and every allowed identification of the pins. It keeps
unfinished tests at a boundary in a set of at most 2,049 sites. The
helper laws factor on the refined histories. Their factors can differ
from the ordinary free laws. Comparing those factors with a priced row
is the separate task in item 4.

## 1. Statement

Fix width k, load q, tile list g, and its assignment to the q helper
labels. Let m be the length of g, u the number of distinct assigned
labels, and Y the restriction to the other q−u labels. For a fixed
target r, let F_a(r) impose **all** the site pins of label a, and write
p_a(r) for its probability on one uniform ticket. The empty list of
pins has probability one. Use the independent product of the uniform
laws on the F_a(r), with zero contribution if any factor is empty.

Let E denote [sides](../../src/Uniform2754HighSourceExchange.lean),
including the terminal guard. At each s = 4b, 0 ≤ b ≤ 11, there is a
partition into histories H refining the actual
[exit key](../../src/Uniform2754HighSourceOrderedEventOrdExitKey.lean).
Write A_s(H) for survival of the completed prefix and forbidden tests.
Let Q_s(H) be the sites still owed at date s. Let G_s be the indicator
of the following conjunction.

* Each x in Q_s satisfies Joined(46−s,s,x).
* The prefix, forbidden and suffix tests with date t ≥ s still hold,
  with the unused-label tests specified in §2.
* The original guard holds.

For any nonnegative payoff f and any union B of those histories,

    E[1_B 1_pins 1_E f]
      = E_r [(∏_a p_a(r)) Σ_{H ⊆ B} P_r(H) A_s(H) E_r[G_s f | H]].    (1)

Here P_r and the inner expectation use the pinned product just
described. Omit empty cells. The outer expectation is over the original
target ticket. The equality holds at each fixed r as well, before
the outer average. In particular B can specify a single actual exit
cell. Sections 2–4 construct the partition and prove (1). Section 5
gives the endpoint law on it.

## 2. First date and aliases

Use [fixedRole](../../src/Uniform2754HighSourceRoles.lean) for an
injection. For a long list take a [coding](../../src/Uniform2754ChainRepairPhysicalKeys.lean)
π and an injection v of its image, so position i uses v(π(i)).
This gives exactly [constrained](../../src/Uniform2754ChainRepairPhysicalCodes.lean).
In both cases the event is the pins intersected with E. Expansion of
the finite sum over the q tickets gives the factor ∏ p_a and the
conditional law above. A head used twice has **one** conditional
ticket and one path log. The permutation argument in
[Pins §1](Uniform2754WorkerThreePins.md) costs at most (q)_u for
injections when bounding the union for E.

The [span](../../src/Uniform2754ChainRepairPhysicalPiece.lean) is 11
throughout this range. [Extraction](../../src/Uniform2754ChainRepairPhysicalAlias.lean)
covers lengths 11 through q+2. No new label is allocated to a repeated
tile at age ten. The first-failure date in
[deepAt](../../src/Alias29ContactsPartition.lean) gives First, and
[regularity](../../src/Alias29ExternalEvent.lean) gives the later Valid
tests and Guard. Thus this projection
applies after extracting a list. It does not assert that every
assignment in the union has that list as its shortest cover.

Write D_t and I_t for Direct and Immediate on the full bucket.
[First](../../src/Alias29ContactsRepair.lean) requires D_t or I_t at
t < j and requires both false at j. The [suffix](../../src/Uniform2754HighSourceTriple.lean)
requires Valid at j < t < 44 and Guard. There is no new Valid test
at j in sides.

At t < j with j+m ≤ t+10, perform the prior test on Y alone.
For an injection this is [restPrefix](../../src/Uniform2754ChainRepairPhysicalSplice.lean)
and [spliceDecomp](../../src/Uniform2754ChainRepairPhysicalPass.lean).
More generally let i_a be the earliest pin age of each head and
I = max_a i_a. Whenever j+I ≤ t+8,
[quiet](../../src/Uniform2754ChainRepairPhysicalQuiet.lean) excludes
every head from both the sibling parent test at t and the two child
parent tests at t+1. The visit or send in D_t needs the former.
Each witness for I_t needs the latter. Hence the test on Y is then
equivalent to the full one. For a legal complete list
[levels](../../src/Alias29CoverComplete.lean) gives I ≤ m−2.
One can use the stronger range with I. For m ≥ 11 the range with m
is empty. Keep the full prior tests elsewhere. In particular one
cannot substitute u for m in the lag merely because there are u heads.

## 3. Processing unfinished tests

Write C(X) for the union of both children of all sites of X and put

    W_t = C({site of helper a at t : a in the full bucket}).

W_t consists of visits at t+1 and sends at t, with no rank test.
For the target sibling S_t, I_t is exactly C({S_t}) ⊆ W_{t+1}.
For a test on Y use only its sites for both D and W.

Initialize Q_0 = ∅. For 0 ≤ t < 46, do the following, in order.

1. For t < j perform the prior test of §2. At t = j require
   ¬D_t and ¬I_t. Record failure in the survival bit A.
2. Put U = C(Q_t) ∖ W_t.
3. If j < t < 44 and D_t is false, put Q_{t+1} = U ∪ {S_t}.
   Otherwise put Q_{t+1} = U.

To prove this rule, write J_t(x) = Joined(46−t,t,x). The
[recurrence and visitedJoined](../../src/Alias29ContactsRepair.lean)
give, for t < 46,

    (∀ x ∈ Q_t, J_t(x))  ↔  (∀ y ∈ C(Q_t) ∖ W_t, J_{t+1}(y)).

Indeed each child needs a send at t or J_{t+1}. A visit at t+1
implies J_{t+1}. Conversely, every child removed by W_t is either
sent or visited, by the two turns of its helper. Repeated children
can be merged because all requirements at a given date have the same
remaining depth.

A new Valid test follows from D_t. If D_t is false, Valid is exactly
J_{t+1}(S_t). **Adjoin that site after subtracting W_t.** A send
with insufficient rank can discharge an old child at the same site
while leaving the new obligation intact. Merging before subtraction
would lose the latter.

At 44 continue the old obligations for two more turns with no new
roots. At 46 test Q_46 ⊆ Visited_46. In this construction Q_46 is
disjoint from Visited_46, so the final test is emptiness. Also evaluate
[Guard](../../src/Alias29ContactsGuard.lean) using the actual sites
at 44, turns 44 and 45, and the terminal words of these same tickets.
The rule proves 1_E = A_s G_s by induction at every boundary. It never
needs to choose a tree of future sends.

## 4. A partition into products

At a boundary s start with the actual exit key. It fixes the target
path, the target digits before s and, separately for every helper,
the [log](../../src/Uniform2754HighSourceOrderedEventOrdActualLog.lean)
of its resolves before s and center flags through s.
[Resolving](../../src/Uniform2754HighSourceOrderedEventCompanion.lean)
is precisely that helper's visit or good send. Thus D_t is an OR of
log entries and is also known on any fixed sublist of labels.
[Clipping](../../src/Uniform2754HighSourceOrderedEventOrdLinkEnd.lean)
is min(16, the sum of the boundary center flags). Restrict the flags
first if a count on Y is wanted.

Keep in addition the following transcript through t < s. Retain all
earlier answers. Each query asks a **single** helper.

* For a needed Immediate test ask whether the site of each eligible
  helper at t+1 is a parent of each of the two children of S_t.
* For every y ∈ C(Q_t) ask whether each helper at t is a parent of y.
  Use the OR over labels to subtract W_t on this set only.
* If the right turn in §5 has occurred, record it.

The query list at each stage is determined by the key and previous
answers. All queries through a cut use only helper positions through
that cut and turns strictly before it. In particular testing Immediate
on day s−1 reads positions at s, with no turn at s. Computing the earlier
keys by truncation shows that the partitions refine as s increases.

Fix any attainable transcript. For each label intersect F_a with its
one-helper log and just the answers recorded for that label. Take the
target path and past-digit class of the key. Their product is exactly
the corresponding history **with pins**. One inclusion follows by
reading the answers. In the other direction, a product member gives
the prescribed logs and then reproduces the same queries and answers
in order. All pin sites depend on the target path alone. This argument
also works with the target fixed. Consequently at positive mass the
conditional law is uniform on that product. Both positive and negative
answers must be imposed in this exact partition.

At block cuts the fresh ordinary rank word of each ticket is still
uniform and independent of the other fresh words when the target is
averaged on its path and past digits. This follows from
[splitRanks](../../src/Alias29PathRanks.lean) and
[ordinary](../../src/Alias29PathWord.lean). Neither pins nor the extra
queries read a future word. At s=44 the same statement holds for the
separate terminal rank. When r itself is fixed, only the helper words
are random. No independence of helper *sites* from the extra answers
is being used.

Summing 1_E = A_s G_s over this partition gives (1). For a live H at s,
split it into its positive extensions H′ at s+4. On each, the tests in
that block are determined or are carried in Q_{s+4}. Thus

    E[G_s | H] = Σ_{H′ ⊆ H} P(H′ | H) A_{s+4}(H′) E[G_{s+4} | H′].

Here and below the probabilities are for the same pinned law. The
identity holds with f inside both conditional expectations. It allows
a bound on **each** extension to be summed with nonnegative incoming
weights constant there. If a weight depends on a finer choice, refine
again or estimate the weighted integral. An
[exitChecks](../../src/Uniform2754HighSourceOrderedEventOrdExitRun.lean)
bound on a larger cell does not supply these estimates.

### A positive alternative to asking about all other labels

For upper bounds, at a required prior miss cover Immediate by all
ordered choices of the two supplying labels on the allowed bucket.
They are distinct by `immediateLabels`. For an old child y, either name
a helper whose site is a parent of y, or continue y to the next date.
On the continue option make **no** test that a helper was unavailable.
Both constructions are exact as unions, by §3. They give upper bounds
for nonnegative integrals when summed. Keep the new root rule, the
forbidden test and the final visit and guard tests. With these choices
only the selected labels acquire a parent test from these choices.
The unselected labels retain their old factors, including any pins
and earlier answers. If a deferred child was actually visited it still
satisfies the continued Joined test. In this variant use the final
visit test, since Q_46 can contain visited sites. No multiplicity
estimate for this alternative sum is asserted here.

The forbidden day is an exception to this positive construction.
After requiring no resolve in any label log, split failure of Immediate
disjointly into (i) the first child has no supplier and (ii) it has
a supplier and the second child has none. A missing child imposes a
negative test on **every** label. This still gives products if the
individual answers are recorded. For an upper bound one can instead
drop failure of Immediate, keeping no resolve at j. In that case the
price has to bound the enlarged experiment.

## 5. Right endpoint at a fixed target

Let the right endpoint have age i ≤ 10 and T = j+1+i. In the frame
of [Pins §3](Uniform2754WorkerThreePins.md) complement future turns if
the target went left at j. In these coordinates write v for the integer
formed by the i target turns on j+1,…,T−1, z for its turn at T, and b
for the endpoint owner's turn at T. That owner's displacement at T
is 1024−v. Its child at turn c relative to twice the current target
position is 2048−2v+c modulo 2049. Since 0 ≤ v ≤ 1023 the only
possibility for a child at 0 or 1 is v=0 and c=1, giving 0. The outcomes follow.

| Outcome at T | Exact condition |
|---|---|
| Visit the sibling | v=0, z=1, b=1 |
| Send to the sibling | v=0, z=1, b=0 |
| Enter the center | v=0, z=0, b=1 |

Use the original digit comparison for a good send. The remaining case
means only that none of these three tests holds. Other obligations
still apply.

On any history above ending at or before T, the owner's bit b is fair
if it has no pin later than T. Flipping just that bit preserves every
query, log entry and pin of the history and exchanges the two bit values.
If this right endpoint is used again at depth ten, the joint pin forces
b=1 by [Pins §3](Uniform2754WorkerThreePins.md). An endpoint at depth
ten sharing an *earlier* head has no later constraint. After T use the
recorded bit. In particular, even if a calculation groups i=9,10 in
a common suffix row, the event here still uses the table above.

Every exit key fixes v and z through the full target path. To obtain
an averaged table, first regroup at the end of day j by forgetting
target turns after j. This regrouping can also be made inside the
front block, using the transcript truncated just after j. Nothing
through j, including the pins, uses those future target turns. Thus
each (v,z) has probability 2^−(i+1) on this **coarser** history.
With p = 2^−(i+2), the visit, send and entry masses are (p,p,p) or
(2p,0,2p) according as b is fair or forced. For branch bounds A,V,S,E′
on the remaining, visit, send and entry cases, the resulting bounds are

    (1−3p) A + p (V+S+E′),        (1−4p) A + 2p (V+E′).

Use bounds for the corresponding conditional integrals, including
everything between j and T. A pointwise bound uniform over each branch
also suffices. For a group hiding the reuse type one may take the
larger valid price per incoming coordinate before a nonnegative sum.
The type is fixed by the assignment. On a given finer history do not
substitute these averaged probabilities for the fixed-path table.

## 6. Last two dates and checks

Both front blocks start at 24. For triples the unused-label range uses
m=3. The last column below is the first possible date for a new
outstanding suffix site, before its next update.

| j | Front day | Triple prior on Y | T range | T in front block | First new site |
|---|---:|---|---|---|---:|
| 26 | 2 | 19…25 | 27…37 | i=0 only | 28 |
| 27 | 3 | 20…26 | 28…38 | none | 29 |

In the first row the i=0 entry is at 28, so it contributes to the
next boundary count. In the second row Q_28 is empty, though the
right owner may act on day 28. No path or rank index beyond the
ticket is needed.

From this directory run the [checks](scripts/Uniform2754WorkerThreePending.py)
with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreePending.py
```

The program checks 300,000 local comparisons on a five-site ring,
including 38,645 where an old child coincides with a new root and
subtracting supply last would change the result. It checks all 8,188
normalized endpoint cases. On the full ring it constructs eight ticket
examples, crossing both dates, both orientations and two lists.

* The triple is (0,0), (1,1), (1,2).
* The twelve-tile list is (10,0) followed by (i,1) for i descending
  from 10 to 0. The first and last tiles use the same head. The
  normalized ten-turn word after the age-zero pin is 512.

Each example uses a prior pair on j−4 and has one site outstanding
at each of 32, 44 and 45, with none left at 46. A copy of the target
path with the same guard word supplies Guard. The ordinary words are
chosen from the actual alphabets. A separate backward computation of
Joined over all sites checks the forward tests. These are positive
examples of sides with the specified pins, with no claim about which
list the shortest-cover selector would choose.
