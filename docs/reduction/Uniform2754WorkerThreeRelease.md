# Choosing the owner at the first pin

**Paper result, unrefereed.** One can leave a marked helper
free until eleven turns before its first prescribed site.
At that cut a helper on center must depart if the cut is
before the forbidden day. This note bounds the cost of the
departure for helpers already on center at block entry.
The bound uses the freedom to defer the assignment of labels
in the sum over injections. It need not hold on a history
that has already selected the label of the departing helper.

## 1. Count the last eleven bits once

Use the notation and geometry of [Pins](Uniform2754WorkerThreePins.md).
Fix a target and a tile list, including any repeats. For one
head let T=j+1+i be the date of its first prescribed site M.
Suppose the start has B uniform bits and B+T≥11. Concatenate
the start with the first T fair turns. Reveal the high B+T−11
bits, giving the integer y. For any choice of those bits,
the remaining eleven bits must form the integer

    z = (M + y) mod 2049.

Indeed the lifted position is 2048 y+z, and 2048≡−1 modulo
2049. A completion exists exactly when z<2048. When T≥11
one may take y to be the site at r=T−11 instead of its lift.
When T<11, some of the eleven bits are start bits.
For B+T<11 the pin is impossible by Pins §3.

Thus for any nonnegative integrand the integral with the
site indicator equals 1/2048 times an expectation over
the uniform high bits and the independent tail. Keep the
indicator of existence and use the prescribed completion.
A repeated label still has to meet every later pin. Apply
Pins §3 to its additional turns, retaining the prescribed
word on the repeat. This identity is for the integral
including the pin probability. Dividing by the exact pin
probability before discarding the existence indicator would
change the estimate.

Independent heads can be treated this way at their own cuts.
Before the cut no test of their future completions is needed.
A test of earlier paths that disregards the unassigned roles
can therefore be run on ordinary free trajectories. A cut
with r<0 is handled before observing the starts.

## 2. A forced departure

Suppose 0≤r<j, so 0≤i≤9. Translate the center at r to
zero. Let p encode the 11−i target turns from r through j.
Write u for its first bit. With 0≤x≤2^i the required site is

    M = 2^i (p XOR 1) + 1024 + x                 if p is odd,
    M = 2^i (p XOR 1) + 2^i−1−1024−x            if p is even,

reduced modulo 2049. A center at r+1 cannot reach M since

    (M − 1024 u) mod 2049 ≥ 1024.

The [check](scripts/Uniform2754WorkerThreeRelease.py)
verifies this over all 24,572 triples (i,p,x), including
i=9 when r+1=j. For an owner at the center at r, 20 triples
have no completion. In every other case the first bit of
z is 1−u. This visits the sibling independently of the rank.

## 3. Replace the centered paths

Take a full four-day prefix block starting at a=4b, with
a+3<j. Fix the target turns, the occupied centers at entry
and the set J of days still required in this block. Days
are numbered locally from 0 to 3. Use a nonnegative
nondecreasing exit value v of the center count. A fixed
added count and clipping can be included in v.

Consider the owners on center at a whose cut r=a+d is
in the block. Until d use their free turns. If still on
center at d they depart at d, as in §2. Ignore owners
after departure for the rest of the block. This is exact
for these local tests. A departure leaves distance one,
then at most 3, 7 and 15 on successive dates. Before any
new distant parent, a return from off center is impossible.
A centered owner also cannot provide an alternate parent
for Immediate in this interval. If it visits the sibling
the corresponding day is already supplied by Direct.

For an upper bound discard any failure of completion on
these paths. Call their resulting experiment A. Form R by
giving the same owners ordinary fair centered transitions
through the block, sharing the turns before their cuts.
Allow ordinary hits and exits on a stay, and ignore all
contributions after the first departure. Leave all other
owners unchanged. Require Direct or Immediate on the days
of J and write W for the indicator times v at exit.

For an affected owner h with cut d, define E_h in R to be
staying from day 0 through d inclusive and failing the rank
on d. Let R(h,d) delete h from R and drop all requirements
through d inclusive. Then on the coupled space

    W(A) ≤ W(R) + Σ_{h with d in J} 1_{E_h} W(R(h,d)).

To prove this, every affected owner's exit contribution
in A is zero. Its only possible hit missing from R is on
its own cut, and that requires E_h. If A succeeds and R
fails, take d to be the last required day with **any**
lost hit among affected owners, even if another helper
covers that particular day in R. Choose h losing a hit
at d. Then every later hit from A is retained without h.
The other owners' alternate pairs are unchanged. The exit count without h
still dominates the one in A, proving the displayed bound.

## 4. Average over fresh ranks and deferred assignments

Assume the entry history preserves the independent uniform
current words of the target and the relevant helpers.
Assume the contribution W(R(h,d)) is independent of h's
word and turns, and depends on the target word only through
the digits after d. For the local test in §3 this holds
when positions and turns are independent of words, all
earlier days have been discarded, and the remaining tests
use only their own ranks. In particular J must be fixed
without inspecting these words. For the
[alphabet](../../src/Alias29Alphabet.lean) of the block put

    L_d = max_s P(helper digit d < target digit d
                  | target digits after d equal s).

The maximum runs over suffixes of positive mass. After
conditioning on that suffix, E_h costs at most
2^(−d−1) L_d against W(R(h,d)). The factor uses d+1 fair
stays, including the hypothetical stay at the cut. The
target digits need not be independent.

| Word | d=0 | d=1 | d=2 | d=3 |
|---|---:|---:|---:|---:|
| Top | 81/85 | 2849/4080 | 11449/22185 | 8711/21675 |
| Second | 236/255 | 587/765 | 745/1377 | 27169/65025 |
| Middle | 1387/1445 | 5833/7225 | 38510/68493 | 909941/2088025 |

Now average the fixed-label integral over the ordered
injections of m heads into q helpers, as in Pins §1.
Retain its original falling-factorial multiplier. Reveal
assignments when needed. If r₀ heads were revealed before
entry and the observed history does not use any remaining
assignment, the remaining injection is uniform into q−r₀
labels. This follows by counting its equally numerous
completions for each choice of a particular head. It is
valid even on a history recording individual helper labels,
provided that history was computed without knowing which
remaining roles they will have.

If c helpers are on center at entry, and m_d of the heads
are assigned to day d, the expected number of these heads
on center is at most

    c m_d / (q−r₀) ≤ c m/q,

since m_d≤m−r₀ and m≤q. For the three lists of ages
(0,1,1), (1,1,0) and (1,1,1) at age zero use c/q instead,
since no earlier age was revealed and at most one head
has this age. This argument assumes roles with the same
cut are chosen together. It does not permit a previous
filter that favors a particular remaining assignment.

Suppose B_d(c−1) bounds the mean of W(R(h,d)) after
deleting any one such owner, uniformly over the choices
of assignments on the entry history. Let m* be 1 in the
special age-zero case and m otherwise. A sufficient
addition to the mean of W(R) is the sum over d in J
with 0≤i=a+d+10−j≤9 and with a possible cut of

    (c m* / q) · 2^(−d−1) · L_d · B_d(c−1).

Use zero when c=0. At a clipped count of 16 one can
use q for c in the coefficient and an upper bound on
all residual counts from 15 through q−1. This last
replacement requires the corresponding padding bound.

## 5. Reproduction and scope

Run with Python 3.11 or later from `docs/reduction`.

```sh
python3 -IB scripts/Uniform2754WorkerThreeRelease.py
```

This checks the completion formula, pin geometries, the
4,495 count inequalities through q=29, all 1,024 centered
paths indexed by cut, rank mask and ordinary departure
bits, and the twelve rank bounds. The only other script needed is
[History](scripts/Uniform2754WorkerThreeHistory.py).

The inequality isolates one correction. It does not
supply B_d, prove that all entry histories preserve the
assignment and word laws, handle an owner entering after
the block starts, or discharge the forbidden block and
pending Joined conditions. They still require separate
arguments. In particular, if a continuation distinguishes
which centered owner survives, a count comparison alone
does not suffice.
