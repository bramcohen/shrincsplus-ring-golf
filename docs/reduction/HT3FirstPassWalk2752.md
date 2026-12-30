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

The measure is charged per event, not per seek chain. With `d j = STEP j + [CUR j ≠ 0]`,
`pos j` the partner index of a suspended cursor, and `owed x = x/2 + x%2`:

    joinCost j = stepLeft(stepCap j, d j) + 220 · (stepCap j − STEP j)
                 + [CUR j ≠ 0] · 4 · (owed (STEP j) − pos j)
    μ = Σ_{nodes} recLeft(cap j, c j) + Σ_{joins} joinCost j + credit
    credit(seek k) = 18 · (9 − ⌊log₂ k⌋) + 50   (between 50 and 212),   credit(resume k) = 0.

Draws are charged `stepCost x = 4(x/2+1) + 40` and records `recCost c = 7c + 435`. One descent
spends exactly 18 of the seek credit; the credit left at any seek is at least 50.

| event | cycles | μ drop |
|---|---|---|
| seek `k`, demanding join with room: descend | `≤ 18` (root 13) | `18` |
| seek `k`, tip with room: tip record `c` | `≤ 7c + 93`, 1 block | `7c + 435 + credit(k)` |
| resume `k`, draw `x` on `k/2` exhausted | `21 + 4·owed x` | `stepCost x + 220 − credit(k/2)` |
| resume `k`, match at partner `i`, pair record `c` | `≤ 89 + 7c + 4(i+1)`, 1 block | `7c + 435 + stepCost x − 4(owed x − (i+1))` |
| seek `j`, suspended (live) join, exhausted after `m` | `30 + 4m` | `220 + 4m` |
| seek `j`, live join, match after `i+1`, pair record `c` | `≤ 98 + 7c + 4(i+1)`, 1 block | `7c + 435 + 4(i+1) + credit(j)` |
| seek of a full frame, or a match at the root | exit | not needed |

The advance weight 220 is needed by the resume-exhausted row: the drop must cover
`21 + 4·owed x + credit(k/2)` with `stepCost x − 4·owed x ≥ 40` and `credit ≤ 212`, so
the weight must be at least `193`.

Every row is checked in Lean (`Inv.descend`, `Inv.tip`, `Inv.resume_exhaust`, `Inv.resume_match`;
the live rows are next). The record-block measure `β = Σ_{nodes} (cap j − c j)` falls by one
at each insertion.

Bound: a suspended join's `stepLeft` already counts its draw as done, and
`stepCost x ≥ 4·owed x + 40`, so `μ ≤ phi c STEP + 220 · Σ(stepCap − STEP) + 212`. Since
`Σ_{joins} stepCap j = 59,981`,

    μ₀ ≤ 685,593,058 + 220 · 59,981 + 212 = 698,789,090.

## Lean plan

Namespace `Alias29.U2752.SignerLog.HT3Walk`, all generic in the image and the code base.

* `SignLogHT3WalkInv2752` : `Inv b r M p s c st cur` (shape, heap, kept registers, x6 root,
  x7 = 0, control point `seek k` / `resume k`, draw path, demanding ancestors with room,
  `JoinOk` for every join, `Received` at a resume, record pointers), `mu`, `beta`.
* `…DescendEvent`, `…TipEvent`, `…Exhaust`, `…MatchEvent` : one theorem per table row, each
  ending in `Inv` at the next point with `cycles + μ' ≤ μ`.
* `…DrawAt`, `…MatchInsert`, `…PairStore` : the shared draw in list indices, the matched pair
  insertion, and the record pointers after it.
* Next: the two live rows, the exits (full seek → batch at `0x5cb8`; root match → offer), then
  `Walk.run` by well-founded induction on `μ`, whose block count is `β₀ − β`.
