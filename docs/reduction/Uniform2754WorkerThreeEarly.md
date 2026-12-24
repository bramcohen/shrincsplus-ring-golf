# A direct bound on all 26 early dates

**Paper argument, unrefereed.** The early sum B in
[Deep §2](Uniform2754WorkerThreeDeep.md) is at most
**395,776,955 ticks** (under 377.443 µG). This includes incomplete
first siblings. The price uses the actual load in each term, prior
to grouping, and rounds up once per width and load. One tick is
2⁻²⁰ µG.

| Width | 29–45 | 46 to last supported load | Last load | Ticks |
|---:|---:|---:|---:|---:|
| 16 | 211,675,572 | 1,199,707 | 68 | 212,875,279 |
| 32 | 177,127,020 | 4,037,459 | 72 | 181,164,479 |
| 64 | 1,690,047 | 47,150 | 73 | 1,737,197 |
| **Total** | **390,492,639** | **5,284,316** | | **395,776,955** |

## 1. Which sum this pays

Use the sources at `ee113a28c82b35999ca111387cd6ee0c3fd856c2`.
The original Early bundle is identical at `710080d33` and
`9cfbdd14`. Both snapshots have the same four Early notes, ten
Early scripts and `src` tree. Use the section and lemma names
when comparing the clarifications here with those snapshots.

Put T=2²⁰. On the uniform draw of q labelled helper tickets a and
one independent target ticket x, define

    E_j(k,q) = { (a,x) | deepAt j k q a x },
    E(k,q)   = ⋃_(0≤j<26) E_j(k,q).

Here k=0,1,2 indexes width u=16,32,64. By the
[definition of deepAt and occurrenceCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsPartition.lean#L15-L19),
each event requires regularity and the indicated first slot.
For i<j, [First at j](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsRepair.lean#L135-L137)
requires Direct or Immediate at i, while First at i excludes
both. Thus the events are disjoint. Commute finite sums with
the two averages in
[`HighSource.before`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Uniform2754HighSourceBill.lean#L10-L19).
The result is `Load.unitCap k · Pr[E(k,q)]`.

By `weighted` there and [the cutoffs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsWaveCases.lean#L31),
the support for q from 1 through 98 starts at 29 and ends at the
inclusive limits in the table. On that support put

    W(k,q) = T · 10^6 · npos k · Load.common k q · Load.unitCap k.

In particular, the quantity to pay is exactly

    T Σ_k Σ_(q=1)^98 HighSource.weighted HighSource.before k q
      = Σ_(k,q in support) W(k,q) · Pr[E(k,q)].                        (1)

No enlargement for a different endpoint is used. There is a
single unit cap in each W. This calculation pays the first input
of Deep §2 directly. The optional split there through `StartBound`
and `BeforePaid`, including its prefix and gap terms, is unnecessary.

## 2. Why the price covers the event

Read [Sites](Uniform2754WorkerThreeEarlySites.md) first. In §2,
Lemma 1 applies `Wave.localStep` with the known-site caps from
`Cyclic.covered`. This extra paper lemma explains the difference
between the two coverage calculations below. Sites gives
a positive sum over choices of actual witnesses at unresolved
turns. It keeps the common target rank word in a block. Returning
labels require additional terms, each from the most recent use
of a label. Sites §4 expands them as directed matchings before
any relaxation of the possible source sites.

* **Loads 46 and above.** Drop the first-slot restriction. The
  44 ordinary slots and the guard are still required.
  [Sweep §§2–5](Uniform2754WorkerThreeEarlySweep.md) prices this
  larger event, including its exceptional mass, at R⁺(u,q).
  The selection inequality in §4 is the step that permits
  summing the possible later uses of one root simultaneously.
* **Loads 29–45.** Here keep the actual first slot. A complete
  cover through depth eleven need not exist.
  [First Lemma 1](Uniform2754WorkerThreeEarlyFirst.md) uses the
  images of uncovered depth-nine cells. The unblocked ones are
  live and their successors are either known or downstream of a
  send. Counting the images gives a lower bound on the amount of
  coverage required at ages six through eight. First Lemma 2
  charges this cover together with the later positions that can
  reuse it. Lemma 11 bounds the entire union E by S(u,q)+B₀,
  with the exceptional mass included just once.

Write P(u,q) for the corresponding upper rational. All W are
nonnegative, so replacing each probability in (1) by P and
taking the ceiling of each product gives the displayed total.
There are 51 low-load rows and 78 high-load rows.

### Exact weights

For a check on the [driver](scripts/Uniform2754WorkerThreeEarly.py),
use [the starting counts and acceptance factor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Short2755.lean#L63-L76)
with [the constants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Short2755.lean#L15-L26).
The three values of npos are 2¹⁸ times

    960·312,       960·100 + 32·312,       32·100.

[`common`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Normalize.lean#L7) is
[`pooled k q`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Pooled.lean#L8-L14) divided by 2²⁰⁰.
For [the unit cap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29HeavySum.lean#L7) use
[scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Heavy.lean#L29) times
[the reweighted rate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29Distinct.lean#L8-L9) at
[Zm](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Windows93.lean#L9). Thus

    Z1 = 5·960 + 6·32,        Z3 = 5·312 + 6·100,
    Zm = 2^18 Z1 Z3 − (36·614407 + 512·36·82 + 512·Z1·6·2),
    scale = 2^81 · 39 · 135 · 255^15 · ⌊2^62 / 255^6⌋ · 4002 / 2^129,
    unitCap k = scale · [745,820,828]_k / (29 Zm).

These are the original source weights in Deep §4 before its
endpoint choices and transfers. The alphabet and wave checks use
the same ticket law for every width.

## 3. What follows with the other inputs

[Guard](Uniform2754WorkerThreeGuard.md), [Partial](Uniform2754WorkerThreePartial.md)
and Deep give J≤193,708,587 on paper. Then

    B + J ≤ 589,485,542,
    1,054,871,357 − 589,485,542 = 465,385,815 ticks.

Substituting in (1) of Deep §2 with its ordered price gives

    T D ≤ 589,485,542 + 6,288,259 + 1,886,773 + 993,375 − 1,851,151
        = 596,802,798 ticks,     D < 569.156 µG.

This last display still requires the other hypotheses of Deep
§§2–4. These include the selector and grouping identifications,
`DeltaPriced` for the same 2,433 ordered cells and prices,
`OneTerminal` and the stated reserve inputs. The allowance belongs
to that inequality. Spending it elsewhere in the proof requires
showing how the other charges enter the same budget.

### What changes with the original window

The two estimates are upper bounds in ticks. They use the
same 129 width and load pairs and round each price up once.
The K column uses [Sites §2, Lemma 1](Uniform2754WorkerThreeEarlySites.md).
The last column uses `Wave.window` for the depth-eight test.
Neither calculation subtracts a visited site. The separate
gap-image estimate in First Lemma 1 is the same in both.

| Term | Per-date caps K | Original window |
|---|---:|---:|
| Width 16, loads 29–45 | 211,675,572 | 418,929,713 |
| Width 32, loads 29–45 | 177,127,020 | 407,803,759 |
| Width 64, loads 29–45 | 1,690,047 | 3,982,893 |
| Subtotal for loads 29–45 | 390,492,639 | 830,716,365 |
| Width 16, loads 46–68 | 1,199,707 | 14,096,015 |
| Width 32, loads 46–72 | 4,037,459 | 110,546,709 |
| Width 64, loads 46–73 | 47,150 | 1,949,126 |
| Subtotal for loads 46–73 | 5,284,316 | 126,591,850 |
| **B** | **395,776,955** | **957,308,215** |
| B + J with the same bound on J | 589,485,542 | 1,151,016,802 |

The original window adds 561,531,260 ticks. Its estimate
exceeds the sufficient B allowance of 861,162,770 by
96,145,445 ticks. Thus that calculation alone cannot
establish the target by this test. The estimate using K
leaves 465,385,815 ticks under the same test.

To compare the row ceilings alone, keep lines starting with
`row `, remove that prefix and retain one LF per line. In
increasing load then width order the two SHA-256 digests are

* K, `73c5e2a86135b3000463447a1d2028ba1d6ddb7c07a489aa657e2b4b757a4775`
* Original window, `ce44c27b296ce1c2b2dac8cf34803bf047e05d715c393df8ae74dea4ad4c36a9`

## 4. Replay and checks

To check the role of the caps separately, use

```sh
python3 -IB scripts/Uniform2754WorkerThreeEarlyCheck.py --coverage
python3 -IB scripts/Uniform2754WorkerThreeEarly.py --wave-window
python3 -IB scripts/Uniform2754WorkerThreeEarlyCheck.py --forward 16 29 --wave-window
```

The first command expands both recursive caps into the flat
descendant formula of Sites §2 and also tests the last depth
alone. All 1,620 cases agree within each calculation. Omitting
the optional decrement for one visited site never changes the
result. Using `Wave.window` with the original z word in place of
the stronger coverage changes 1,361 entries and reduces the sum
of required lengths by 30,421. In 23 cases the requirement
becomes zero, all in loads 67–73. Sweep §2 then uses its constant
choice of one with a zero outgoing vector. The separate K cap
for images in First Lemma 1 is unchanged. For width 16 and load
29 both directions give 95,821,611 ticks in this comparison.

### Main calculation

Run from the directory containing this note, using Python 3.11
or later with assertions enabled. The first command is the full
calculation. The second isolates the largest row. The others
exercise the [alternate checks](scripts/Uniform2754WorkerThreeEarlyCheck.py).

```sh
python3 -IB scripts/Uniform2754WorkerThreeEarly.py
python3 -IB scripts/Uniform2754WorkerThreeEarly.py --low 29 --high 29 --width 16 --trace
python3 -IB scripts/Uniform2754WorkerThreeEarlyCheck.py
python3 -IB scripts/Uniform2754WorkerThreeEarlyCheck.py --forward 16 29
```

The [input reader in Deep](scripts/Uniform2754WorkerThreeDeep.py)
checks the pooled data. The [wave checker](scripts/Uniform2754WorkerThreeEarlyWave.py)
reads the stored wave bounds and checks 80,136 further scan codes.
The [word checker](scripts/Uniform2754WorkerThreeEarlyWords.py)
reads the ordinary and guard alphabets. All generated arrays stay
in memory. The output lines give width, load and ticks, in order
of increasing load then width. `--trace` adds bracket probabilities
rounded up in units of 10⁻³⁶, separately by branch for low loads.
The total uses the unrounded rationals from the contractions.

The full run prints **129** rows. The last line gives SHA-256
`8fd4a57f5978504381c33a3a6f84b654cc9ff1c202e08a11fe270a67fcb3e1b5`.
The hashed lines contain width, load, the reduced probability
bound as a Python `Fraction` in decimal text and the tick ceiling,
with single spaces and a final LF per line. Both runs below gave
this digest and identical ceilings. Times are elapsed seconds
including input checks. Peak resident sizes are in bytes.

| Python | Seconds | Peak resident size |
|---|---:|---:|
| 3.11 | 1,570.96 | 809,648,128 |
| 3.14 | 1,734.86 | 819,544,064 |

The alternate checks count minimal interval sets in order of
increasing right endpoint, retaining the first cell unique to
the last interval. They compare 29,073 summary counts, 156,588
coefficients for reinserting named sites and 1,022 near-boundary
words. Repeated application of both child maps to explicit sets
agrees with the bit representation in all 172,430 gap-image tests.
For three load and rate pairs the checks also maximize over every
legal tail length. They include 297,465 selection inequalities.

For the low-load word matrices the alternate calculation evaluates
the survivor polynomials at 2⁶⁰⁰. The sum of the coefficients is
at most `2025·(16·2025)^18·(64·2025)^14 < 2^600` outside the first
block and `255·(16·255)^33 < 2^600` in it. Thus digits give the
survivor coefficients. A direct signed sum over supersets checks
all 752,688 entries, including zeros. The forward replay marks
whether an exit limit has been crossed and uses a separate
component for a changed slot. At width 16 and load 29 both
directions give 71,332,751 ticks. This check shares the target
profiles and site prices. It tests the contraction, including
the use of identical prices on both sides of each subtraction.

These replays check finite arithmetic. Review of the physical
arguments and a kernel proof of the new bounds remain open.
