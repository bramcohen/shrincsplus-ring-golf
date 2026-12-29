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

    Φ = Σ_{j ≥ 2} (cap j − c j) · (7 cap j + 435) + Σ_{j < 412} (2 cap(2j) − STEP j) · (4 cap(2j) + 40)

Each record pays for its insertion, its twin scan and one descent chain. Each STEP pays for its
partner scan, its advance and the reseek. A suspended scan's tests are charged once across
visits (`Lazy.Progress.advance`). At the HT3 capacities (C = 59570, Σ cap² = 119499898) the
initial `Φ ≤ 1.343e9` ordinary cycles, and the HASH blocks are at most `C + 1`. The second pass
and the builder fit in the rest of 4,408,522,852 (the account in
Uniform2754WorkerThreeLogCap2752.md §Startup).

## Lean plan

* `Walk.Inv s` : `Inventory`, the control invariant, the registers (x6 root, x7 = 0, x3
  control, x2, x28), the mark bank and LiveHeap.
* `Walk.event` : from `Inv s` at `seek` or `resume`, a FixedSegment run reaches one of: `Inv t`
  with `Φ t + cost ≤ Φ s`; exit A; or the batch entry.
* `Walk.run` : well-founded induction on Φ.

Reuse `TopSeekDispatch` (seek, join, first_child), `TopSeekDescend`, `Lazy.Entry.run`,
`Arrival.dispatch`, `Round/Work.trans`, `Progress.advance` and `TopTwins`. These are all
generic in the image and the frame.
