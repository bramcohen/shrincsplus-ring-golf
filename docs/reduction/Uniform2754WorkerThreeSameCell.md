# A four-day comparison depends on the choice of history

**Paper example, unrefereed.** A proposed way to bound a block
is to keep its entry history and pay for non-direct days with
independent fees and a sum of four warm terms. On the history
below the resulting charge is at most **125** in units of
2^−40. The event costs at least **192** in the same units.
A different admissible entry history covers this example.

This distinction matters for [MarkerStep](../../src/Uniform2754HighSourceOrderedEventOrdWindowStep.lean)
17–21. It allows a choice of [Slots](../../src/Uniform2754HighSourceOrderedEventOrdWindowSlots.lean)
16–24. The example rules out requiring the original history
in this local comparison. It leaves the general existence
question and the padded price open.

## 1. The local comparison

Use width 16, five free helpers, block 3 (days 12–15), no
forbidden day and no initially paid days. Fix a zero target
start and path. In [jointCell](../../src/Uniform2754HighSourceOrderedEventOrdLinkCell.lean)
16–19 use [targetPast](../../src/Uniform2754HighSourceOrderedEventOrdSlicePast.lean)
14–16 and one whole log through date 12 per helper.
Each helper starts on center. Four first depart on day 2.
The fifth first departs on day 11. Choose earlier rank tests
to pass while on center, possible for example by equality.
The fifth then resolves all earlier days through day 11.
Fix earlier digits and logs only. Current rank words are
fresh by [weight_word](../../src/Uniform2754HighSourceOrderedEventOrdDrawUniform.lean)
17–32, since changing a current word preserves those tests.

Write D_t for [Direct](../../src/Alias29ContactsRepair.lean#L48-L55)
and I_t for Immediate. Let R be the probability that every
one of the four days satisfies D_t or I_t. Take the exit
value identically one. This tests local resolution only,
with no suffix or guard obligation.

Set a=1/1024. Use the prefix fees

    c = 5·4/2048² = 5a²,            w = c/4.

Both are exact multiples of 2^−30. Set Z_t=1 on D_t and
Z_t=c otherwise. The [groupPay](../../src/Uniform2754HighSourceOrderedEventOrdMultiPayout.lean)
charge with these four single-day warm terms is

    B = E[∏_t Z_t] + w Σ_d E[∏_{t≠d} Z_t].

The warm shift of two at exit has no effect on a constant
continuation. All five expectations here use the same cell.

## 2. Why R exceeds B on the original cell

The first four sites at date 12 range from 512 to 1023.
All earlier positions after departure are off center and
unable to resolve. Therefore the four sites at date 13 are
independently uniform in [1024,2048). The fifth owner stays
nearby but strictly off center after departure and supplies
neither a resolution nor an alternate parent in this block.
In particular D_12 is impossible.

**Lower bound for R.** Assign the first three labels, in any
of six orders, to sites 1025, 1026, 1024 respectively at date
13. The first two supply I_12 by [History §4](Uniform2754WorkerThreeHistory.md).
From 1025 take turn 0 to visit site 1, resolving day 13.
From 1024 take turns 1,0,1. This helper enters the center,
stays while sending on day 14, and visits site 1 on day 15.
The day-14 rank comparison passes with probability at least
one half by symmetry of two independent identical words.
Indeed the site and turn conditions are invariant under
replacement of either current word. Applying weight_word
to both tickets gives independent identically distributed
day-14 digits U and V. Exchanging them gives
P(U≥V)=(1+P(U=V))/2. The lower bound here averages over
these words and need not hold for fixed failing digits.
The four specified turns cost a factor 1/16. The six label
orders are disjoint, so

    R ≥ 6 a³/32 = 192 a⁴.

**Upper bound for B.** Each of the four active owners can
resolve day 13 only from 1025. At date 14 its lifted range
is [2048,4096). Just two values have residues 0 or 1025.
Thus each owner has probability at most a of resolving
either specified day. From 1025 its two children have
residues 1 and 2, neither capable of resolving day 14.
The owners for D_13 and D_14 must be different. Their site
tests give P(D_13 and D_14)≤12a² independently of ranks.

Now Z_12=c, and Z_13 Z_14 Z_15 is at most one on the
intersection and at most c elsewhere. The three warm terms
that keep Z_12 cost at most wc each. Hence

    B ≤ (c+w)(12a²+c) + 3cw = 125 a⁴.

This comparison includes all four cold factors and all four
warm terms, so the gap survives summing the whole block.

## 3. Changing the history can pay for this example

First bound R above on the original history. It requires a
1025,1026 ordered pair on date 13. Neither member can help
on day 14. Its site at 14 is in {1,2,3,4}, and its site at
15 has distance at most nine from center. Among the two
other active owners a direct resolution on day 14 costs at
most 2a. Without such a resolution the two alternates at
date 15 are necessary. Each has mass at most a for either
owner, by counting residues in an interval of length 4096.
A union bound on the ordered pairs gives

    R ≤ 12a²(2a+2a²) < 0.024a².

For the comparison cell keep the target and use five
helpers departing on day 1. This cell also has positive
mass, entry count zero and five off-center slots. It meets
the slot conditions with q=5 and m=0. Now the sites at
date 12 are independently uniform in [1024,2048).
Require exactly one 1025 and one 1024. The first visits
on day 12. The second takes turns 1,0,0,1 and passes the
rank tests while staying on center on days 13 and 14.
All four days then resolve directly.

Count the two rank tests jointly. For block 3 the
[digits](../../src/Alias29Paths.lean) 12–14 use positions 1
and 2 of [middle](../../src/Alias29Alphabet.lean) 23–24.
Of 1445² ordered pairs of words, 551783 have both helper
digits at least the target digits. Thus even the ordinary
term on the new cell is at least

    20 a²(1−2a)³ (551783/1445²)/32 > 0.16a².

So this choice of slots suffices for the stated local
comparison. For a general argument one must supply admissible
histories for every required entry condition and continuation,
or compare directly with a proved upper bound for the book.
The calculations here give no general rule to choose them.

## 4. Reproduction

From `docs/reduction`, using Python 3.11 or later, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeSameCell.py
```

[SameCell](scripts/Uniform2754WorkerThreeSameCell.py) checks
the site supports, the prescribed turns and the two inequalities.
It counts rank pairs by a histogram of the two digits read from
the source, preserving their dependence within each word.
