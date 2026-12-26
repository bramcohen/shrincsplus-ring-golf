# A named pair at the start of the next block

**Paper argument, unrefereed.** A chosen last pair in
[Witness](Uniform2754WorkerThreeWitness.md) buys one
extra center. This note uses that center over a full
four-day block. There is a choice about which turns
to reveal. Keeping both turns whenever the other
helpers suffice avoids a new observation of a send.

## 1. Statement

Use the free four-day block of
[Free block §1](Uniform2754WorkerThreeFreeBlock.md).
In particular all four days are active, q≤29, the
target path and word are fixed, and each helper has
an independent fresh middle word. Fix a required
subset J. Take a nonnegative increasing function v
of the number of centers at exit. Keep the original
abstract payment, including its single warm sum.
For clarity, with A=1/1024, define

    c = q(q−1) A² / 4,    w = c/4,
    Z_i = 1 on an abstract hit, c otherwise,
    R(J) = E[(∏_{i in J} Z_i) v(M)
              + w Σ_{d in J} (∏_{i in J except d} Z_i) v(M+2)].

Here M is the abstract center count on exit.

Allow two named helpers at the entry date. They occupy
the two alternate sites for the preceding sibling.
Call them C and H as in
[Carry §5](Uniform2754WorkerThreeCarry.md).
Keep both in q. On the right start C off center
and H **on** center. All other helpers have the
ordinary hypotheses of Witness §1. In particular
there is no exclusion at either site for any other
label. The histories must leave the named helpers'
turns fair and independent of the other paths. There
are no cuts or outstanding tests in this statement.

The positive cover in §§2–3 of the required Direct
or Immediate events has expected payment at most R(J).
It charges **γ = 17/16** per chosen pair in this block.
It charges v at the physical exit count N, increased
by one for a chosen last pair in this block. This
increase is separate from the center used at entry.

The result can be used after bounding a nonnegative
continuation on the actual histories of each term by
the stated shifted v, as in Witness §1. In particular
one must justify the continuation on the named sites.
The factor γ is available once per new pair. Spending
part of it in [Cut §4](Uniform2754WorkerThreeCut.md)
reduces what remains for later blocks.

## 2. A weighted comparison without the incoming pair

Multiply the physical summand for U in Witness (1)
by γ^|U|. The right side (2) is unchanged. The weighted
bound holds under its three-day and four-day hypotheses.
It also holds for the one-day and two-day **active
suffixes** used in Witness §4 at onset. For two days
this uses profile A for every residual helper. This
statement assigns no multiplier to the earlier special
pair on day h−1 of [Onset](Uniform2754WorkerThreeOnset.md).

Use the same sharing, mass split and rank reduction as
in Witness §§1–3. The only change in the product is that
a choice of the letter C_i multiplies its term by γ.
Every completed assignment uses C_i exactly once for
each i in U. Unselected C sites have no such factor.
The integer checks are specified in §5.

## 3. What to disclose at the boundary

Number the new days 0 through 3. Let b be the preceding
target bit, t the first new one and u the first turn
of H. At the translated entry center zero the offsets
of (C,H) are (1026,1025) for b=0 and (1023,1024)
for b=1. Use the actual hit test on H at day zero.
With step(x,u)=2x+u modulo 2049, a visit means
step(H,u)=1−t, and a send to the sibling is possible
on the other turn only with a passing rank.

Neither named owner can furnish a new alternate
letter during this block. C gives no hit or entry.
Following a repeat H stays off and can grant only
day zero. Following a change it gives no hit on day
zero. It can enter then, and can supply centered
grants until its next departure. These facts follow
by the first-step and distance checks in Carry §5.

For the other owners use the **true** common paths
of Witness §1 and delete days they supply. Keep their
common exits as a fixed shift of v. Write J′ for the
remaining requirements. In every case below, charges
for these paths and for either named owner can be
restored on the right by retaining their actual book
outcomes and ignoring gains not used. We may lower the
fees to those for the residual owners. In particular
this never relies on a warm term at a deleted day.

### A change

Use 1−u as the turn of the abstract center. The real
H enters exactly on its stay. Share the next centered
turns up to departure or exit. Delete the real hits
they supply and shift by any real centered exit.
On a miss the real H stays off. In either case §2
applies to the remaining requirements and owners.

### A repeat

If 0 is absent from J′, leave u hidden. If H passes
its first rank, either turn supplies day zero and
either turn of the abstract center does too. Remove
that requirement in this case. Use §2 on the rest.

Suppose now 0 is required and H fails its rank. For
each fixed choice on later days, let D be the indicator
that some other remaining owner gives the day-zero
direct grant of Witness. Put P=γ c₀h₀ for the ordered
pair count there including its weight. Take both of
the following options when available.

* For a direct grant keep **both** turns of H if D=1.
  If D=0 take just the visit u=b.
* For every named pair on day zero keep both turns
  of H. Make no test of D in this option.

This covers every success. In the direct option D is
determined by the other owners' grant logs. On the
visit-only branch the displacement after the visit is
one in absolute value. No branch identifies a failed
send by H. In particular no failure test on the other
owners is needed for the pair option.

After averaging u the day-zero factor is exactly

    (1+D)/2 + P = 1/2 · 1 + 1/2 · (D+2P).              (1)

The other owners' tests, their exits and the possible
last shift are independent of u. On the right condition
on the abstract center leaving or staying on day zero.
Both cases have probability one half.

* On departure the center grants day zero. Use §2
  without that day, giving the first term in (1).
* On a stay use §4 below. It pays the second term,
  including the **doubled** ordered count on day zero.

The split in (1) is an identity of masses. It need
not pair a particular abstract turn with a particular
physical turn. Check the continuation on the actual
physical options before taking this average.

## 4. Paying the second half

The abstract H is on center just after day zero. Use
only the hit at its **first later departure**, ignoring
all rank gains, later hits and its exit. The first
departure is on day d=1,2,3 with probability 2^−d,
or absent with probability 1/8. Independently the
abstract C starts off and can grant day zero with
probability A. Ignore its other gains and its exit too.
These choices use no additional fee.

Apply the mass split of Witness §2 to the remaining
owners. The choice of shared paths there precedes (1).
The nonshared part may include the compensating silence
from that split. Remove each such silence and its
matching right-hand mass, discarding the right-hand
gains. Use the n remaining profiles and the fees at n.
In (1) the two bonus owners are distinct from these n.
The extra abstract grants remain independent at every
choice of profiles. No true hit is used to delete a
choice of pair after passing to an upper profile.

For S a subset of the four dates, multiply the
abstract mass avoiding all hits in S by

    (1024 − [0∈S]) (8 − 4[1∈S] − 2[2∈S] − [3∈S]) / 8192.     (2)

This is the probability that neither extra grant hits
S. Use this factor throughout the inclusion and
exclusion for both the ordinary and the warm terms.
It has degree zero in the exit variable. On the left
double the coefficient selecting C₀. All other
operations are those of §2. The check covers all
required masks, including ones omitting zero.

In the integer comparison put the numerator of (2)
in the abstract product with no residual owners and
multiply the physical product by 8192 at comparison.
The bound on the number of ordered choices with the
weights included is

    2 (1+29·28·17/16)^4 < 2^41.

The checker reserves these bits and the thirteen
extra scale bits before computing the field width.
The same prefix sums as in Witness §3 test all exit
thresholds. A last pair requires two distinct owners
exiting off, so the shifted count on the left cannot
exceed n.

## 5. Checks and scope

Use Python 3.11 or later, C++20 and GMP as in
[Free block §6](Uniform2754WorkerThreeFreeBlock.md).
From `docs/reduction` run

```sh
python3 -IB scripts/Uniform2754WorkerThreeIncoming.py
python3 -IB scripts/Uniform2754WorkerThreeWitness.py --weighted-onset
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --weighted-pairs --jobs 3
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --weighted-pairs --jobs 3
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --incoming-repeat --jobs 3
```

The [short check](scripts/Uniform2754WorkerThreeIncoming.py)
solves the two alternate sites directly from the
children. It checks 2,048 path steps, 16,240 payment
identities at loads 2–29 and 131,072 avoidance cases
by enumeration. The [onset check](scripts/Uniform2754WorkerThreeWitness.py)
tests 930 one-day and 3,720 two-day thresholds.

Use `--audit-only` on any of the three
[block commands](scripts/Uniform2754WorkerThreeFreeBlock.py)
to compare the integer product with explicit assignments
on the small duplicated-owner tests of Witness §5.
The full runs use the same distributions, changes and
counts per mask as there. The last run tests (2) with
the doubled day-zero pair.

| Days | Payment | Change masks | Thresholds |
|---|---|---:|---:|
| 3 | γ per pair | 4 | 1,343,048,960 |
| 4 | γ per pair | 8 | 1,025,489,920 |
| 4 | (1) second half | 8 | 1,025,489,920 |

The argument gives a free block with an incoming pair.
It addresses the first turn of H. A positive C may
still return nine turns later, as in
[Reset §4](Uniform2754WorkerThreeReset.md). That
later payment, the use of prescribed paths, the
forbidden day and the identification with an evaluated
matrix remain separate.
