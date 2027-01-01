# Checking the 624 warm terminal inequalities at 2752

## Certificate boundary

Use the cut-26 comparison of [Warm charge](WarmCharge2752.md). A small
certificate consists of **26 rows of four naturals**, in billionths
of a µG. For q = 3,…,28 take the direct witness ceiling P and the
three terminal width ceilings U in order 16,32,64. The
[checker](scripts/warm_stages_2752.py) with `--caps` emits them from
the repaired load statements and the four published width tables.
The flattened decimal list takes 1,059 bytes including spaces.
Use one numerical reduction per load if memory permits. Splitting
the width checks gives 78 reductions and can repeat shared work.

* Direct, q = 3,…,7, q = 8, q = 9,…,11, q = 12,…,28.
  Use the five small proofs, the load-eight checker, the authorized
  tariffs and the generated fees respectively in
  [Warm inputs](WarmInputs2752.md). For clarity the q = 8 calculation
  uses all 15 masks. In the last three families the numbers of
  (q,m,k) cash cells are 135, 495 and 5,355. Check each frozen sum
  against its computed cell or prove an upper replacement and use
  monotonicity of the nonnegative final rate. Use the two schedules
  and the bands before the final price comparison. For each load
  with computed direct price a/b the last test is b positive and
  10⁹ a ≤ P b. Keep the `Tight.Witness (2^500)` side conditions.
  The signed slack is P minus groupedCaps, with loads 1 and 2
  zero. The 26 P sum to 958,914,184,783. Subtract 931,674,851,055
  once to obtain 27,239,333,728.
* Terminal, use the settings and prefix obligations of
  [Warm plan §§2–3](WarmPlan2752.md). In particular for q ≥ 20
  use (⌈10000 u^q/w⌉, ⌈10000 · 2^192/w⌉) at width u and exact
  weight w. At those nine loads supply Check and readiness before
  bounding measured. Through 19 use the published settings with
  joined. Keep both spill roundings. These are prerequisites for
  the price check below.

The small list does not certify any computed numerator by itself.
The expensive input is a proved evaluator, with **no** table of
asserted intermediate answers. The existing numerical witness statements,
including their limits, are indexed in Warm inputs. The reductions
below give a cheaper evaluation schedule for the terminal part.

## Three families

Write b = 7−p and w = W/D for the positive reduced weight including
10⁶ and unitCap. Put L_b = 2^192 deckUnit(gridUnit,i,q,b) for b ≥ 1.
For each width compute the seven nonnegative numerators A_b of
[finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
summed over positions d. Add the four terminal fees **after** their
individual ceiling divisions. Everything preceding them in the
backward evaluation is linear. The following are the families.

| p | Rows | Numerator or proof |
|---|---:|---|
| 7 | 78 | Zero by the two successive mask tests below |
| 0 | 78 | Dot of prescription 6 with the final fee at offset 2 |
| 1,…,6 | 468 | Young expansion of prescription b−1, then one starting transition and the shared ordinary suffix |

For p = 7 the root has e = l = 0. Only the empty demand is possible.
With h = 0 the first zero word is forbidden. With h = 1 block one
would require bit zero in its demand. Its start position is
4−a ≥ 1 for a = 1,2,3. No such mask survives. This proves zero
for every binomial summand, independently of the root denominator.
See [High walk §4](Uniform2754WorkerThreeHighWalk.md).

For the other 546 tests use positive L_b and form

    C_b = ⌈10⁹ W A_b / (D L_b)⌉,      Σ_{b=1}^7 C_b ≤ U(q,u).

An upper dyadic m·2^e in place of A_b uses a left shift by max(e,0)
on m and by max(−e,0) on the denominator. The ceiling gives
10⁹ W A_b ≤ C_b D L_b separately, even at zero. Thus the 624
individual allowances can be **computed** inside the proof. Put
C₀ = 0 and use units(b,i) = 10⁶ C_b, index 3b+i, in
[total_le_ceiling](../../src/Uniform2754LightRecordCeiling.lean).
The seven denominators also divide L₁ by the deck recurrence. A
single ceiling after scaling to L₁ would suffice for a width sum
but need not recover each stage allowance.

| q | Root | End | Young | Sum of width caps |
|---|---:|---:|---:|---:|
| 3–9 | 21 | 21 | 126 | 36,608,571 |
| 10–12 | 9 | 9 | 54 | 833,798,375 |
| 13–19 | 21 | 21 | 126 | 29,230,677,762 |
| 20–28 | 27 | 27 | 162 | 73,612,818,956 |

The sum is 103,713,903,664. With the direct witnesses this gives
1,062.628088447 µG before the single 0.123 fee. A replay needing
the *particular* old C_b can check their equality as well. Neither
the proof of the sum nor the size estimate requires that equality.

## Reducing the shared walk

Start with the inner and outer matrices of [Warm plan §4](WarmPlan2752.md).
For q ≤ 12 use exact integers, and above 12 use the upward bounds
of High walk and [Last walk §2](Uniform2754WorkerThreeLastWalk.md).
Compute the end once, including the separate offset-2 case. At
b = 6,5 share ordinary values and starting inner products across
widths because the scale is (4096,1), kind 4 and the suffix is
common. At b = 4,3,2 use each width separately. Thus 11 ordinary
block-width pairs per load suffice. Starting outer sums always use
their own prescriptions. No ordinary block one is needed.

For the inner matrix fix c = k+e+l, x, tx, rem, remTag as in Warm
plan. Rows are triples k,e,l. Write r = e+l. The columns are
(h,s,t), with h the outgoing bit, s the new count and t the new
tag. The following reductions use the support in
[SixRank.group](scripts/Uniform2754WorkerThreeSixRank.py) and
[Walk.terms](scripts/Uniform2754WorkerThreeWalk.py).

1. A demand with d positive bits consumes 2d entrants. Its polynomial
   has degree at most k+r−2d+d = c−d. Thus only empty demand
   contributes at s = c and there the tag is reset to zero.
   Empty demand uses tags 0,1, so there are 2c+1 columns per h.
   Nonempty demand uses tags 2,3 with s < c, giving 2c per h.
   Incoming bit one requires e ≥ 2 and uses only nonempty demand.
2. When r > 5 only the empty projection is used. For a fixed
   demand the coefficient is independent of h before applying the
   zero-word test. Replace two allowed columns by their sum in the
   continuation, retaining the coefficient once. Never merge the
   h = 0 column into a forbidden starting term. For r ≤ 5 compute
   signed rank differences exactly before any nonnegative packing.
3. At a key also needed for a start, compute the bit-zero starting
   row, then add only the omitted empty-demand h = 0 dot to get
   ordinary bit zero. This uses no subtraction of upper bounds.
   The extra dot has 2c+1 columns. The starting row has 6c+1
   columns through r = 5, then 4c+1. Elsewhere ordinary bit zero
   has 8c+2 then 4c+1. Ordinary bit one has 4c then 2c columns.
   For that bit there are max(0,r−1) rows at r instead of r+1.
4. At block one for widths 16 and 32 the first two demand bits
   are unavailable and the early linear form vanishes. Thus e = 0
   suffices. There is only one row per r and only the starting
   mode. Width 64 still needs all r+1 rows.

For the outer matrix put n = q−k−x. The columns e,l have count
choose(n+2,2), reduced to choose(n,2) at ordinary bit one and to
n+1 at the two restricted starts. For fixed k,x,tx,y,ty there
is one starting row, or one ordinary row per z,tz. A zero age
has only tag zero. Positive starting ages have two tag options.
On an ordinary step the new y,z tags are copied from the preceding
x,y, with a reset at zero. Consequently b = 2 needs only two
options at both y,z and b = 3 only two at z. The other positive
ordinary ages allow four. This includes a walk beginning at any
later starting block. These counts also bound the remTag choices
in the inner batches. They do not truncate the final cold profile.

## Packing with an explicit precision test

An exact fallback uses the natural radix in Warm plan §4, taking
out a common power of two from dyadics. Round only after recombining
the pieces of an inner dot. This gives at most the old upward replay
by monotonicity, because each old rounded result is a representable
upper bound for the unrounded dot. Keep the scalar base multiplier
outside. This suffices for the old caps without any fixed digit
width assumption.

For a fixed-width trial let a nonnegative matrix H multiply v with
n ≤ 435 columns. Use w = 91, R = 2^192. Delete zero columns of v
or zero their matrix entries. Take F_i with 2^(F_i−1) ≤ v_i < 2^F_i
on the remaining columns. For each nonzero row choose G_j similarly
for max_i H_ji 2^F_i. Use zero for a zero row. Form

    X_ji = ⌈H_ji 2^(F_i+w−G_j)⌉,       Y_i = ⌈v_i 2^(w−F_i)⌉.

Multiply the words with digits X_ji at jn+i and Y_i at n−1−i.
No digit carries since n·2^(2w) < R. Digit (j+1)n−1 multiplied
by 2^(G_j−2w) bounds the dot. Each scaled factor before rounding
lies in [0,1) in units of 2^w, so each product error is at most
3·2^−w in units of 2^G_j. The maximizing column contributes at
least 1/4 in those units. The relative excess is at most 12n·2^−w.

This scale varies by input vector. It must be paid for in packing.
Along a path through six transitions there are at most twelve such
dots, since the two pieces of an inner sum are parallel. With exact
additions and base factors the relative inflation over the same
unpacked inputs is at most (1+5220·2^−91)^12−1 < 2^−74. This
estimate concerns the transition matrices alone. The final price
test must still pass. Use more precision or the exact fallback
on a failed width. A relative bound cannot justify rounding down
to a previously printed integer.

## Reuse the packed matrices

The fastest schedule to try first is a variant of the 192-bit test.
Fix the F_i **once per matrix**, for example take the negative
binary length of the largest coefficient in column i. A zero
column can be dropped. Use the same X and G as above with these
new F_i, independently of v. For each vector take J so the largest
v_i 2^(−F_i) lies in [2^(J−1), 2^J). Return zero on an all-zero
vector. Use

    Y_i = ⌈v_i 2^(w−F_i−J)⌉,     output scale 2^(G_j+J−2w).

Again every exact product is bounded by its rounded product with
absolute error at most 3·2^−w in units of 2^(G_j+J). The 1/4
lower bound need no longer hold. In particular the 2^−74
relative estimate above is **not** used for shared matrices. Test
the returned width price directly and revert to vector-specific
scales or the exact dot on a failed check. This requires no bound
on the number of failures for soundness.

At fixed q and b the inner matrix depends on kind, mode, c and
the side of the r = 5 cut. Keep the scalar base outside it.
For b ≥ 2 the kind is always 4. The ordinary outer matrix depends
on width, n, y, ty and the column restriction e ≥ 2 if applicable.
Indeed [incoming](scripts/Uniform2754WorkerThreeSixFlow.py) uses
k,x only via n, and tx enters the vector. At fixed n the row count
summed over y,ty is 1+g_z n+g_y(n+g_z choose(n,2)), where g_y
and g_z count positive tags. Recount every starting outer matrix.
The resulting upper counts of matrix digits to **construct** are

    41,691,805 inner + 1,223,086,735 ordinary outer
        + 203,444,202 starting outer = 1,468,222,742.

This is distinct from the 32,822,647,418 digits to multiply below.
It assumes one construction per key within a block and no reuse
across loads. To limit storage, process an ordinary outer bank
at fixed n, looping over k+x = q−n and the corresponding tx.
The necessary inner results are indexed by k,x,tx,rem,remTag,e,l
and so belong to just this n. Compute and discard those panels in
turn while keeping the smaller inner matrices indexed by c. At
1 µs per constructed digit the model adds 1,468 CPU seconds
instead of 32,823. It still needs 1,423,392,970 vector entries to
pack and 469,118,013 output digits to extract. At 1 µs per entry
these add another 1,893 seconds. These figures assume the first
trial passes and omit overhead outside these operations.

## Expected Lean cost and limits

The checker counts dense matrices after the reductions above. A
digit here is one matrix position in the larger packed operand.

| q | Inner products | Outer products | Inner digits | Outer digits |
|---|---:|---:|---:|---:|
| 3–12 | 392,328 | 447,720 | 69,843,885 | 74,211,913 |
| 13–19 | 2,306,192 | 2,080,792 | 1,075,540,385 | 1,396,252,931 |
| 20–28 | 11,237,520 | 8,656,584 | 12,138,424,179 | 18,068,374,125 |

At 20–28 this replaces 68,201,341,800 dense positions by
30,206,798,304, at the cost of more products. Across all loads
there are 25,121,136 products. The largest matrix has 49,155
digits, or 1,179,720 bytes at 192 bits. This excludes the cached
continuations and generated fees.

The [timing probe](scripts/warm_stages_2752.c) prices the actual
shapes with random operands and multiplicities. Two local runs
gave 3,730–3,869 CPU seconds at 192 bits, 5,629–5,888 at 256
and 9,639–10,022 at 384. These are multiplication-only proxies
outside Lean. At 192 bits budget about 3,900 CPU seconds for these
products alone. An extra 100 µs per group adds 2,512 seconds.
Even 1 µs per matrix digit adds 32,823 seconds, already over ten
serial hours with multiplication. A viable kernel pilot must use
bulk packing, reuse or sparsity. Generic per-entry evaluation is
a poor bet. No full Lean time or memory pass follows. Test the
q = 28 end and b = 6 first, including the menu, coefficient
construction, scale selection and extraction. Earlier blocks
reuse the same kernels. Charge the direct proofs separately as in
[Warm pieces](WarmPieces2752.md).

## Optional closed ceiling for the ordinary widths

Only if trading slack for time, replace the width in **ordinary**
blocks 2–4 of width 64 by 16. At width 32 replace block 4 and also
block 3 for q ≥ 24. Keep all original thresholds, prefixes, weights
and young starts. Share ratios to the suffix deck, converting their
denominators when changing widths.

Divide both variables of [incoming](scripts/Uniform2754WorkerThreeSixFlow.py)
by den to absorb den^(q−e−l)/den^q. Only spare factors now depend
on width. Their linear coefficients are fixed 1/2048 or num/den.
In units of 1/4096 the latter at blocks 2,3,4 equal respectively

    1+1/(u−1),     1+1/(2(u−1)),     1+1/(32(u−1)).

Thus replacement increases coefficients. In a path monomial let f_b
count nonconstant spare factors chosen at block b. Then Σ f_b ≤ q.
Indeed c₂ ≥ f₂, the first two counts at block 3 sum to c₂, and
the first three at block 4 sum to c₃+x₃ ≥ c₂+f₃. This leaves at
most q−f₂−f₃ spare for f₄, independently of oldest-age clipping.
For shorter suffixes start the argument later with omitted f's zero.

The whole nonnegative sum therefore grows by at most R^q, using
the largest replaced coefficient ratio R. At width 64 take 21/20,
at width 32 take 14911/14895 below load 24 and 961/945 thereafter.
The original paper caps predict sufficiency of ⌈R^q U⌉. Check the
larger walk directly against that ceiling in Lean, using one width
ceiling after scaling all seven numerators to L₁. Individual upward
roundings of the enlarged prices need not fit. The omitted passes
are unnecessary even for that check. Recheck any fixed-precision
version against its ceiling.

The extra sums are 5.595408402 and 0.389405429 µG for widths 32
and 64. The alternative terminal cap is 109.698717495 µG, joint
after fee 1,068.735902278 µG, leaving 0.590003722 µG. Ordinary
pairs drop from 11 to 7 below 24 and 6 thereafter. The resulting
15,635,982 products cover 18,776,676,413 digits. At 192 bits the
probe with `--envelope` instead of `--shapes` gave 2,024 CPU seconds
versus about 3,900 (5.4% of 20 thread-hours) by default. At 1 µs
per constructed matrix, vector and output digit add 947 + 898 +
270 seconds. Prefix, end, menu and kernel overheads remain open.

## Reproduction

From the repository root run

    python3 -I -B docs/reduction/scripts/warm_stages_2752.py
    python3 -I -B docs/reduction/scripts/warm_stages_2752.py --caps

The default checks the witness totals, denominator nesting, settings,
840 sampled rank rows and 84 synthetic packed rows. It does not
recompute the 624 prices. For that replay supply the two transcript
paths from [Four receipt](Uniform2754WorkerThreeFourReceipt.md#replay)
as positional arguments. For the optional timing probe compile
the C file with optimization and GMP, then pipe the output of
`--shapes` to the executable. Its output has no role in the proof.

To compare the vector, output and shared matrix counts with the
[replay manifest](replay.toml), run

    python3 -I -B tools/replay_notes.py warm_stages_2752

The default checker reads direct prices from the [repaired sources](https://github.com/bramcohen/shrincsplus-ring-golf/tree/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src).
The replay runner skips this check if that commit is unavailable locally.
