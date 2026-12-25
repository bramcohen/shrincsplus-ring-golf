# Which turn can follow a lag-ten pair?

**Paper result, unrefereed.** A lag-ten marker in a pair of
alternate parents restricts the next target turn. Before
the last pre-marker day it forces a repeat. On the last
pre-marker day it forces a change. Thus a possible hit on
the following day and a possible new center require
different payments.

## 1. Statement

Use [History §§1–3](Uniform2754WorkerThreeHistory.md) on
whole positive logs through t, with t<j, fixed target
path and fixed ranks. A pinned owner has its earliest
site pin at T=j+1+i≤45, 0≤i≤10, with the specified
[marker](../../src/Alias29ContactsFrontier.lean#L8-L9)
at x, 0≤x≤2^i. Further conditions must leave these fibers
unchanged or be handled separately. Use independent owner
fibers. The conclusions also hold after averaging over
such products with the same hypotheses.

Suppose Immediate holds without Direct and one of the
two alternate parents at date t+1 is supplied by an owner
with T−t=10. Put m equal to the missing turn on day t.
Call the parent at distance 1023 from the continuing center
C and the one at distance 1024 H, as in
[Free block §3](Uniform2754WorkerThreeFreeBlock.md).

* The lag-ten owner supplies C. If t<j−1 the target repeats
  its turn. H may then resolve day t+1, and neither owner
  enters the center on that day.
* If t=j−1, the target changes its turn. H cannot resolve
  day t+1. It can enter the center at date t+2, and only
  that owner of the two can do so.

On any specified day with at most B eligible lag-ten owners
among q, set β=B(q−1)/(255 · 511). The pair event has
probability at most β. The event that such a pair also
contributes a center at date t+2 has probability at most

| Date and partner | Bound |
|---|---:|
| t<j−1 | 0 |
| t=j−1, no partner with i=10 | β/4 |
| t=j−1, allowing a partner with i=10 | β/2 |

The bounds apply before any test revealing which alternate
was used. They do not assert a fair turn after a pin.

## 2. Short pin geometry

Translate the target site at t to zero, working modulo 2049.
Write D=T−t. The first D−i target bits starting at t and
ending on j form the integer p, most significant bit first.
The residue M of the pin is the one in History §3. Every
site y with r steps left reaches M exactly when

    (M − 2^r y) mod 2049 < 2^r.

The two alternate sites at t+1 are H=1025 and C=1024+2m
in these coordinates. The children of H are 1 and 2, the
two possible centers at t+2 on a change. They include the
sibling on a repeat. The children of C supply neither a
hit nor an entry on day t+1.

The [integer check](scripts/Uniform2754WorkerThreeTurn.py)
enumerates D=2,…,12, i=0,…,D−2 and every p and x. There
are 98,256 tuples. It tests H with r=D−1. For D≤10 none
can reach the pin. For D=10 it also tests C with r=9.
The counts allowing C at i=0,…,8 are respectively

    1022, 766, 638, 574, 542, 526, 518, 514, 512.

Each of the first eight groups has equal first two bits.
The last group always has different first two bits. Since
D=10 means t=j−9+i, this gives the two cases in §1.

Finally, on a change, test the center at t+2 given by those
two bits, with r=D−2. Of the short pins, only D=12 and
i=10 permit entry. There are 2,048 such tuples. This
last test is on the partner's pin. Its i can differ
from that of the owner supplying C.

## 3. Count the site and turn together

The C probability is at most 1/255 by History §2. For
the H owner with lag D≥11 the child-site numerator there
is H₀(h+1) H₀(D−1), with H₀(s)=⌈2^s/2049⌉. To require
the particular turn that enters the center replace the
second factor by H₀(D−2). The denominator still counts
from the same history through t. This bounds the joint
event without dividing by the probability of H. For a
free owner the additional fair bit gives a factor 1/2.

The checker sweeps all the original denominator cases.
The resulting upper bounds for the H site together with
entry are 1/2048 free, 1/2047 for D≥13 and 1/1023 for
D=12. Use §2 for impossibility at D=11 and for the
restriction at D=12. Multiplying by the bound on C and
summing over the at most B(q−1) ordered pairs proves §1,
since 2047≥4 · 511 and 1023≥2 · 511.

There is a distinction between taking a quarter of the
pair bound and taking a quarter of a smaller estimate
that already includes the free owner's turn. For example
take j=13, t=12 and target start and turns zero through
day 12, followed by turn one. Two owners start centered
and first depart on day two. Their sites at date 13 before
pinning are independent and uniform on [1024,2048). The
earlier logs do not refine these intervals. Pin the first
at i=8, x=0. Then M=1024, and exactly 256 sites in that
interval reach it in nine steps, each by one string.
One is C=1026. The free owner at H=1025 enters on turn
zero. Thus this specified pair and entry have probability

    1/(256 · 2048) > 1/(255 · 2048 · 4).

This example concerns a specified pair of whole logs.
It makes no assertion about the weight of an entire
schedule.

## 4. Payments to test in a block calculation

For a repeat one can grant t and t+1. For a change
without entry one can grant t alone. For a change with
entry grant t, leave t+1 to the remaining owners, then
grant the later required days in the affected block and
allow one extra center at exit. Never turn a forbidden
day into a paid resolution.

If t is the last day of a block, the two additional cases
can instead be recorded separately in the outgoing row.

| Case on entry to the next block | Already paid local days | Extra exit count |
|---|---|---:|
| Ordinary | None | 0 |
| Repeat | 0 unless forbidden | 0 |
| Entry on a change | 1, 2, 3 except a forbidden day | 1 |

The table describes a proposed charge. Proving the
continuation comparison on these finer histories, including
the other owners, overlapping requirements and any
forbidden day, remains necessary. The one-pair bound
does not by itself prove a product rule for the invoice.

## 5. Reproduction

From `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeTurn.py
```

The check uses the integer functions in the History script.
It reports the short-pin counts, the three rate maxima
and the example probability 1/524288.
