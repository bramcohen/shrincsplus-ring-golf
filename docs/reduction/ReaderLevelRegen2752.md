# Generate the level prices from the existing integer checks

W21.48 regenerates 87 price vectors on the S projection, saving
475000 B for an illustrative extra 50 CPU s and 0 μG. W21.49–50
are smaller alternatives that keep expensive levels literal.
These are high-risk timing estimates. Do not subtract bytes from
a projection which has already removed the same hexadecimal data.
The checkers and their kernel proofs are unchanged.

## 1. Recurrence

Use Alias29SearchRows at 315d20a4c3fd2e91085b340eaacfafb9e81ff30a.
In Alias29.SearchCost let S = 2^64 and W = 2^32. Generate each
candidate in definition order. Use its own lev arguments z, b,
C, A and B. In particular two different child lists must stay
different. Retain the length n of the proposed vector, the tips
and the three owners lists. Use the same full 200 expansion for
each child. Form G from grid Nat.mul, gE its last price, and
initial cursors l = G and cs = thin 48 G 2 2. Start with T = 1
and previous price p = S.

At each of n steps, set c = 2^b and X = (T−1)c. Drop keys ≤ X
from l and keys ≤ X + ⌊X/8⌋ + 16c + M from cs, where M is 401,
901, 2026 at b = 2,3,4 and zero otherwise. Set pc = headP cs.
Use the exact integer numerator R from cells lines 72–77.
For T ≤ 80 start run0 on **G** with prow b at T−1. For T > 80
start run1 on **l**. Both stop the dense prefix before pc,
continue on cs and charge remaining weight at gE. Start each
accumulation at W and zero. The next value is

    v = max p ((R + W − 1) / W).

Append v and use it as p for the next step. Retain both dropped
cursors. Increment T by max 1 ⌊T/200⌋. Do not round R through
floating point. For fixed children the scan state and R do not
depend on the earlier prices in this level.

The arithmetic interface in Lean is

```lean
theorem cell_minimum (p R v : ℕ) :
    max p ((R + 4294967295) / 4294967296) ≤ v ↔
      p ≤ v ∧ R ≤ v * 4294967296 := by
  rw [max_le_iff]
  omega

#print axioms cell_minimum
```

Indeed writing R = qW + r with 0 ≤ r < W, the quotient is q
when r = 0 and q+1 otherwise. The two tests of cells are
therefore equivalent to the displayed lower bound. Inductively
the sequence passes both tests and is pointwise least for this
fixed schedule and input. A passing table could still differ.
The direct equality replay below is essential to the claim of
identical prices.

## 2. Candidate interface

Use a computable mirror of the grid and scan for candidate data.
The existing noncomputable recursors are unnecessary in the
generator. Retain two list tails as cursors. In one, update q to
min q t and add g·(q−min q t) to acc. For a pair point also
apply the corresponding 4096·ent update with the same g before
moving on. Reuse the already generated pair rows. The mirror
must not execute the independent Python pair reconstruction.

For example replace only the data term for Alias29Diff7.v17
using the same Mathlib candidate materialization as the source.

```lean
def v17 : List Nat := eval% generateLevel 18447261662779191468 8 1492
  (full 200 v15) (full 200 v16) 1030
```

Here generateLevel takes three naturals, two lists of naturals
and the output length, returning a list of naturals. This is a
proposed interface. Keep the exact lev17 conjunction with
7183 < (full 200 v17).length, root, fee and all axiom reports.
For an integration audit compare each entire generated list by
reflexivity with the original decoded list under a separate name.
The certificate still checks the candidates directly with
decide +kernel. No hash comparison replaces a proof.

## 3. Independent integer replay

Run `python3 -I -B docs/reduction/scripts/ReaderLevelRegen2752.py`.
The script reads the 11 source files by git show, decodes the
old data and computes each level using previously regenerated
children. It obtains early pair rows independently. With r buckets
and n,m ordered draws, choose x,y draws assigned to the last
bucket. Multiply the count for the remaining draws at r−1 by
choose(n,x) choose(m,y), adding xy to its pair count. This is a
disjoint exhaustive partition. Start with one empty assignment
at r = 0. Discard counts above 79 since later shifts are
nonnegative. A coefficient is bounded by 16^90 = 2^360, so
368-bit packed lanes have no carries. Take cumulative counts
times 2^20 divided by r^(n+m), rounding upward. Only the b = 4
pair rows are needed among these 87 levels. At other b used
here prow is empty. For an empty row list the skipped dense
prefix p ≤ X only receives W, hence contributes zero.

Two replays agreed on all **42975** level prices. The additional
1104 owner entries are unchanged. The SHA256 of the comparison
lines is `28ad265f6e32510e136e1f645558505d4c1c0ee070d32f43939552f6c002e734`.
The Python run does not test Lean throughput.

## 4. Pricing

Count only removed hex digits. Allow 96 B per selected call
plus 8192 B shared generator source and round the net down.
Select a vector when 100 times its digits minus 100 times 96
exceeds the threshold times its point visits. Keep every other
vector in its existing representation.

| Row | Threshold | Vectors | Digits | Point visits | Net B saved | Extra CPU s |
|---|---:|---:|---:|---:|---:|---:|
| W21.48 | 0 | 87 | 499555 | 4948333 | 475000 | 50 |
| W21.49 | 8 | 80 | 411519 | 3591769 | 390000 | 36 |
| W21.50 | 10 | 52 | 220960 | 1395564 | 205000 | 14 |

The seconds column assumes 10 μs of extra build CPU per visited
point inclusive of setup, pair updates and list expansion,
rounded up once, with no credit for eliminated decoding. At
100 μs the full alternative instead costs 495 CPU s. Kernel
replay should see identical literals if materialization succeeds.
Pilot Uniform2754V4.v1 for 206656 visits and Alias29Diff7 for
mixed child inputs and early pair rows. If extra seconds are
too costly, keeping the seven least efficient vectors literal
buys about 14 modeled seconds for 85000 B against the full
target. Check source, peak and CPU jointly in the queue.
