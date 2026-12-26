# Rates after asking about a previous Immediate

**Paper result for [item 5a,c](CandidateObligations.md).** The
[whole-log rates](Uniform2754WorkerThreeHistory.md) can be used
after earlier negative answers with one local exception in the
ordinary class. A negative answer about the site **being priced**
can raise the off-center parent bound. All three increases in the
ordinary table below are attained on histories with successful
continuations. Section 4 gives a way to use the old rates in a
weighted comparison. This distinguishes a bound on a conditional
cell from one on its contribution to the sum.

## 1. Scope and rates

Fix the target path and the ranks of all tickets. Consider a helper on the
prefix t < j, 1 ≤ j ≤ 27. Use its log of center flags through t
and resolves before t. Allow earlier [Pending](Uniform2754WorkerThreePending.md)
queries for Immediate. At each date r ≥ 1 through t a query, if
made, gives both answers about the children of the sibling on
day r−1. Use a fixed transcript in the product partition there.
The query at date t is called final here. One may also fix a required alternate by naming a positive witness.
In that case there is no query on the other helpers.

Assume the helper is off center at t. Either it is unpinned or
its first pin is at T=t+D with D ≥ 10. For D=10 use an actual
marker of this cover, with T=j+1+i. Extra pins of the same owner
after T have constant conditional weight at its prescribed site.
The argument does not condition on future success, a particular
shortest cover or the existence of an unrevealed witness.

Write b for the target turn on a date r. Relative to the center
at r, the two distant parents for a current resolve and a center
entry respectively are

    A_r = 1025−b,          B_r = 1024+b.

The first can resolve by visiting or by a send of sufficient rank.
At r ≥ 1 write u for the preceding target turn. A query tests the
three sites

    S = 1−2u,      C = (if u=1 then 1023 else 1026),
                   H = (if u=1 then 1024 else 1025).

Indeed S supplies both children and C,H supply one each. H equals
A_r on a repeat and B_r on a change. All sites are modulo 2049.

In the table a **parent** means the event of occupying A_t. A
**child** means occupying a specified one of C,H at date t+1.
It does not include visiting the sibling. The parent rates apply at t, the child rate at t+1.

| Origin in §2 | Lag D | Parent, final query omitted | Parent, final answer negative | Child, either |
|---|---:|---:|---:|---:|
| Ordinary | 10 | 1/511 | 1/510 | 1/255 |
| Ordinary | ≥11 | 1/1023 | 1/1021 | 1/511 |
| Ordinary | Free | 1/1024 | 1/1022 | 1/1024 |
| Exposed | 10 | 1/255 | 1/254 | 1/127 |
| Exposed | ≥11 | 1/511 | 1/509 | 1/255 |
| Exposed | Free | 1/512 | 1/510 | 1/512 |

These are upper bounds. In the ordinary class the omitted-query
parent bound still works with a negative answer **unless** the
origin is non-root and h=10 in §2. With no final query the same
site bound works for B_t and C at t, except for an already named
site, as follows also from the numerator below.

A **positive** final answer fixes the site. At S or C both event
probabilities are zero. At H the parent event holds exactly on
a repeat, the child event is impossible. A center at t also
cannot supply the alternate child. The lag-ten geometry still
permits only C at t+1 by [History §3](Uniform2754WorkerThreeHistory.md).
These distinctions apply before any test of a good send.

## 2. Split at the last observation

On a fixed positive record with no final positive answer take the
last s < t with a center, a resolve or a positive site answer.
These three indicators are known. Where such an s exists, partition
by prefixes up to and including the site at s, before its turn.
The following list gives the origin of the remaining bits. Here h
counts the bits through the position at t, and e is the first
possible age for a new distant observation.

* If the site at s is on center, it must depart. A stay would
  contradict the choice of s or the final off-center flag. Begin
  at distance one after that turn, h=t−s−1, e=10.
* At an off-center resolution the site is A_s. A failing rank
  forces a visit, giving the same distance-one rule. With passing
  rank keep both turns if permitted. Begin at A_s before its turn,
  h=t−s, e=10. A query at s+1 distinguishes a visit from a send.
  If it fixes a visit that site is itself a later positive answer.
  If it excludes the visit, start after the forced send at distance
  two, h=t−s−1, e=9.
* A positive S at s gives distance one, h=t−s, e=10. A positive C
  gives h=t−s, e=9. For H on a repeat use the resolution rule if it
  resolved. Otherwise it made a bad send, giving distance two after
  the turn. For H on a change the center outcome is ruled out, so
  start at distance one after the turn. In these last two forced
  cases h=t−s−1 and e is 9 and 10 respectively.
* With no such s include the B bits of the start, B=4,5,6. Take
  h=B+t and e=11. Remove the target start. Set B=0 in every other
  case.

Call e=9 exposed, and e=10,11 ordinary. Membership in either class
can also be retained as part of the split. Earlier queries through
the site at s and the rank comparisons used in selecting the rule
are fixed. A later pin can forbid one of the two allowed first
turns. Count completions on both together in the paired rule.

Here is the distance check behind e. From a distance-one start,
the absolute difference at age a is at most 2^(a+1)−1 before
wrapping. At the root it is at most 2^a−1 counting the start.
At the respective last early age 9 or 10, equality at +1023
requires a last target bit zero and equality at −1023 requires
one. Both give the wrong sign for C. After the paired turn the
distance is at most two, giving at most 3·2^(a−1)−1 at ages a≥1
through 9. From a disclosed C the first step has distance at most
four, giving 5·2^(a−1)−1 through age 8. From distance two the bound
is 3·2^a−1 through age 8.

Thus no new C or distant parent is possible before e. Nor can
the path first return to the center or visit a new sibling
without such a parent. The initial paired turn can of course
visit its sibling. Its answer at the following date has already
been accounted for.

## 3. Count surviving strings

Write U(a)=ceil(2^a/2049), L(a)=floor(2^a/2049).
For a pin use F(a)=U(a). Without a pin put D=0 and F(a)=2^a.
If h+1<e both events are impossible. Otherwise use the lower
count before any final negative answer

    n = (if pinned then L(h+D) else 2^h)
        − [B>0] F(h+D−B)
        − Σ_{a=e}^{h−1} 3 U(a) F(h+D−a).

All a-bit continuations of a fixed start give consecutive integers. The same
holds when the root bits are included. At each intervening date
delete both distant parents and C. This suffices even with the
negative answers. H is already one of the two parents. An S
would require a visit from the center or A at the preceding
step. Keeping a bad send is unnecessary for this lower count.
There are at most U(a) prefixes per deleted site, each with
at most F(h+D−a) completions. All strings retained this way
meet the silence and off-center conditions and every recorded
negative. With a fixed pin, the earlier prefix and the later
tail multiply these counts by a common factor.

Use the upper counts

    P = [h≥e] U(h) F(D),
    J = U(h+1) U(D−1) if pinned, and U(h+1)/2 otherwise.

P counts the parent. J counts the specified alternate child, with
the additional free bit averaged in the unpinned case. Both may
ignore intermediate exclusions. With no final query divide both
by n. With a final negative answer, C and H remove at most 2P
more strings, so divide by n−2P.

There is one improvement for the parent at D=10. If H=A_t the
negative answer rules it out. Otherwise H=B_t and B_t cannot
reach the pin. In fact translate the current center to zero
and write M for the pin in these coordinates at date T. Then

    (M − 1024 B_t) mod 2049 ≥ 1024.

The [check](scripts/Uniform2754WorkerThreeAnswers.py) tests this
over every i=0,…,8, the 10−i target bits through day j and
x=0,…,2^i, using the two orientations in History. This covers
the range since t<j and T=t+10. Only C can be deleted when
a parent remains possible, so P/(n−P) suffices here. Keep the
two-site deletion for J.

The same check evaluates the displayed fractions over B≤h and
h+D≤45+B, checking positive denominators wherever used. This
gives the table and the age restriction following it. The split
is by prefixes, never by the forced completion of the later pin.
Sum the resulting estimates with the actual weights of the pieces.

## 4. Use the omitted-query rates without losing a requirement

Stop just before asking about day t−1's Immediate, with the logs
already known through the center flags at t. Keep all earlier
answers. Suppose the prior test is still needed on the eligible
bucket and Direct there failed. This is a union of pairs of
positive witnesses. In fact no eligible helper visited the
sibling. The test therefore needs some a at C and a different b
at H, both at t. Do not select the first supplier by excluding
earlier candidates.

Let K be one such product history before the query, E_l the
parent event at t or the alternate child event at t+1 for owner
l, and f any nonnegative payoff. Write I for this Immediate
test and W_ab for the event that the specified pair supplies
it in that order. Then

    E[1_I 1_{E_l} f | K]
      ≤ Σ_{a≠b} P(W_ab ∩ E_l | K) E[f | K, W_ab, E_l].       (1)

Omit empty intersections. If l is distinct from a,b, the
probability on the right is

    P(a at C | K) P(b at H | K) P(E_l | K).

Each factor has just the previous conditioning, so use the
omitted-query bounds appropriate to that owner. The center
case gives zero for any of the three distant site tests.
The first two probabilities can instead be priced a step
earlier by including the day t−1 log restrictions in the
integrand there. When l=a the intersection is empty. When
l=b it is empty for the child, and for the parent it is W_ab
on a repeat and empty otherwise. In particular there is **no**
small parent factor for this last repeat. Use the actual turn
and rank to test a resolve, or explicitly grant it.

To prove (1), sum the indicators of all ordered supplying
pairs and multiply by the nonnegative integrand. The product
law on K proves the three-factor formula. This works even if
the later computation uses the exact transcript. Sum that
computation on the intersections in (1), keeping the actual
answers inside f. If the preceding Direct already succeeded,
simply integrate over the unused answers. For a test with no
need to constrain E_l, the same argument just omits that event.

This places the old ordinary bound on the contribution before
the final query. It does not divide by the probability of
passing that query. The future integral in (1) still needs a
bound with these conditions, including any selection of the
same owner again. In particular one may not replace its value
by an average in a larger exit cell.

## 5. Sharp ordinary examples

Use width 16, all starts zero, t=12 and the triple (0,0),
(1,1), (1,2). The target's first 12 chronological turns form
the integer 1027, followed by zeros. A final helper copies
the target, including its terminal word, except for two
ordinary rank words as described below. Write the other
helpers' prefixes in decimal, padded on the left to the
given length, then continue by zeros.

| j | Prefix length | Three marked prefixes in order | Other prefixes before the copy | Owner being tested |
|---|---:|---|---|---|
| 20 | 22 | 514, 3587, 1537 | 2048 | Middle |
| 21 | 23 | 3074, 0, 6146 | 4096 | Right |
| 20 | 22 | 514, 1538, 1537 | 2048, 3072 | Free with prefix 3072 |

Set V=(0,1,3,8), W=(1,1,3,7). In block 2 give the target V
and the copy W. In block 5 use W and (0,1,4,7) for j=20,
V and (0,0,4,8) for j=21. All other helpers match the target's words. Use matching legal
words elsewhere.
All these words are in the [middle alphabet](../../src/Alias29Alphabet.lean).
The copy loses exactly on 11 and j. At 11 there is no resolve
and the pair is supplied. At j both tests fail. All other
ordinary days resolve, and all required tests on the unused
bucket hold. The copy supplies the terminal guard. The script
also checks the Joined recurrence backwards on the ring.

In each example the tested helper is on center through date 1,
then departs. At t its 10 remaining bits since departure give
an integer r from 0 to 1023. All have the same log through t.
The earlier necessary Immediate query is the one for day 11,
where S,C,H are at absolute sites 1026,1,2. A negative answer
for this helper removes sites 1 and 2 when present. Other
helpers still supply both children. The parent in question
is site 3. It remains in all three cases.

| Lag | Condition before asking | Count before | Count after | Conditional parent mass |
|---|---|---:|---:|---:|
| 10 | (1538−1024r) mod 2049 < 1024 | 511 | 510 | 1/510 |
| 11 | (2048−2048r) mod 2049 < 2048 | 1023 | 1021 | 1/1021 |
| Free | All r | 1024 | 1022 | 1/1022 |

At either pin there is exactly one completion per admissible r.
At lag ten r=3 sends and has sufficient rank in the displayed
extension. The probabilities in the table are for the site
before observing that day's rank or the later success. The
extensions demonstrate positive mass, without imposing their
future details on the history. No conclusion about a total
price or the shortest-cover selector follows.

From this directory run with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeAnswers.py
```

The check covers 45,752 early state tests, 11,260 lag-ten
geometries, 3,560 rate rows and all three examples. It imports
the helpers from History, Left and Pending.
