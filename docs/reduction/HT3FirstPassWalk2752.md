# HT3 first pass: the lazy walk and its potential

Owner opus-g1. Part of the capped signer's startup segment (M3 of the HT3 start plan).
The code is `_read`, `_tip`, `_pair`, `_batch` and `_offer` of `generators/ht3_image_2752.py`
at `[0x5808, 0x621c)`.

## State

Frames `j` run from 1 to 823 in heap order. The root is 1, joins are `2 ≤ j < 412` and tips
are `412 ≤ j < 824`. Each nonroot frame has a record count `c j ≤ cap j`, which is
`Lazy.Inventory`. Each join (and the root) also has `STEP j` and `CUR j`. The draw child is
`2j + (STEP j mod 2)` and the other child gives the partners. With `k = STEP j / 2`, the draw
is slot `k` of the draw child. The partners are the first `k + (STEP j mod 2)` slots of the
other child.

**Control invariant (first pass, x7 = 0).** There is a path `root = f₀, …, f_m = x4` in which
each `f_{i+1}` is the draw child of `f_i`. Every `f_i` with `i < m` is *waiting*: `CUR = 0`
and the draw child has exactly `k` records, so its draw slot is the next record. Every other
join is either *fresh* (`CUR = 0`, draw child count `k`) or *suspended* (`CUR ≠ 0`, draw child
count `k + 1`, with CUR a slot in the partner range). Records are produced only on demand, so
the child counts are fixed by the parents' STEP and CUR.

## Events

1. `seek j` with `c j ≥ cap j` → `full` → `batch` (x4 = x28, x7 = 1). This exits the pass.
2. A join with `CUR = 0` descends to its draw child (about 18 cycles per level).
3. A tip produces record `c j` (nonce `c j`), with one HASH, reduce and insertion. It then resumes
   the parent.
4. On resume or a suspended seek, the frame scans its partners at 4 cycles each.
   - On a match it saves CUR and inserts with one HASH and a twin scan of at most `7 c + 5`,
     then resumes its parent. At the root it offers instead: an untwinned match is *selected*,
     returning 0x1010 with x10 = 1 (exit A); a twinned match goes to batch.
   - When the partners are exhausted it does `STEP + 1`, `CUR = 0` and `seek`.

## Potential

The charges are exact triangular sums (src/SignLogHT3WalkPotential2752.lean). Record `n` of a
frame pays `7n + 435`: its twin scan over `n` older entries (at most `7n + 5`), the insertion
and one descent chain. STEP `x` of a join pays `4(x/2 + 1) + 40`: a scan of at most
`x/2 + 1` partners, the advance and the reseek. With `stepCap j = 2 cap(2j) + 1`,

    Φ = Σ_{2 ≤ j < 824} Σ_{c_j ≤ n < cap j} (7n + 435) + Σ_{1 ≤ j < 412} Σ_{STEP_j ≤ x < stepCap j} (4(x/2+1) + 40)

and `Φ ≤ Φ₀ = 685,593,058` (`phi0_eq`). Of this, frames 2 and 3 records are 367,367,352 and
the root's STEPs are 207,014,104. A suspended scan's partner tests are charged once across
visits (`Lazy.Progress.advance`). At the frame-5 handler, the frame 2 and 3 record parts of Φ
remain as `Σ_{n ≥ c} (7n + 435)`. They are handed to the M5 fill charge, which must be
triangular in the same form.

## Lazy schedule and control invariant

The lazy range code (TopSeekRows.range with x7 = 0) fixes the schedule. At STEP `x` a join draws
record `x/2` of child `2j + x%2` against the first `x/2 + x%2` records of the other child. So
every left/right pair is tested exactly once. Siblings have equal capacities.

A join is in one of three states:

* *demanding*: CUR = 0, not drawn, with `c(2j) = (x+1)/2` and `c(2j+1) = x/2`. The drawn child
  owes record `x/2`. An untouched join is demanding at `x = 0`.
* *suspended*: drawn, with CUR the saved scan cursor inside the partner range. The drawn child
  has `x/2 + 1` records.
* *active*: drawn, the scan running in registers.

Control is at `seek k` or at `resume k` (k just inserted a record).

* Every strict ancestor of the control frame is demanding toward it, with room (`c < cap`).
* Every other join is demanding at `x = 0` or suspended.
* A join's list grows only while its parent demands from it, and only by one record per demand.
  The demand began with a seek on it that found room, so no insertion overflows.

## Accounting

Let `d j = STEP j + [j drawn]` and `Ψ = Σ_j 4 · (partners left in j's current scan)`. Then

    μ = phi c d + 200 · Σ_j (stepCap j − STEP j) + Ψ + 200 · [control at a seek].

Here `phi` is the triangular potential above, with draws charged `4(x/2+1) + 40`. A seek chain
from the root costs at most `13 + 8·18 = 157` before its terminal frame. Re-entering a suspended
join costs dispatch 6, join 9 and range 9.

| event | cost | μ drop |
|---|---|---|
| chain, then tip record `c` | `≤ 157 + 7c + 93` | `7c + 435 + 200` |
| chain, then suspended join, match `i`, pair record `c` | `≤ 181 + 4i + 5 + 68 + 7c` | `7c + 435 + 200 + 4i` |
| chain, then suspended join, exhausted after `m` | `≤ 181 + 4m + 5` | `200 + 4m` |
| resume, draw `x`, match after `i+1` tests, pair `c` | `≤ 15 + 4(i+1) + 73 + 7c` | `≥ 40 + 4(i+1) + 7c + 435` |
| resume, draw `x`, exhausted after `m₀ ≤ x/2+1` | `20 + 4m₀` | `4(x/2+1) + 40` |
| chain to a full frame, or root offer | exit | not needed |

`μ₀ ≤ 685,593,058 + 200 · 59,981 + 200 = 697,589,458`.

## Lean plan

* `Walk.Inv s` : `Inventory`, the control invariant, the registers (x6 root, x7 = 0, x3
  control, x2, x28), the mark bank and LiveHeap.
* `Walk.event` : from `Inv s` at `seek` or `resume`, a FixedSegment run reaches one of: `Inv t`
  with `Φ t + cost ≤ Φ s`; exit A; or the batch entry.
* `Walk.run` : well-founded induction on Φ.

Reuse `TopSeekDispatch` (seek, join, first_child), `TopSeekDescend`, `Lazy.Entry.run`,
`Arrival.dispatch`, `Round/Work.trans`, `Progress.advance` and `TopTwins`. These are all
generic in the image and the frame.
