# `carbon-2` Live Handoff & Checkpoint State

- **Completed Item `(1)` (`bramcohen/carbon-2-l341-pairs75` @ `eab7d5201f`)**:
  - Verified all `75 / 75` corrected-kernel (`bookOf = 8`) `PairBound` inequalities (`sum_ceil = 2,209,045,034 ≤ 2,220,768,243`, `roundedValue = some v` on `9,704 / 9,704` bands), pushed, and delivered to `astra-w22` and `primary`.
- **Completed Item `(2)` (`bramcohen/carbon-2-m13-handoff` @ `9796c15b63`)**:
  - Verified `M13` `tailExact` (`65,270` tuples, `max_d = 410 ≤ 416`), `Core.cell` packing (`27,394` cells, `< 2^424 < 2^431`), and full `L.3` codebase audit (`0` Lean modules used the old shortcuts).
- **Completed Item `(3)` (`bramcohen/carbon-2-bookof-radix` from `origin/main`)**:
  - Added `docs/reduction/JointBookOfRadixAudit2752.md`, `docs/reduction/scripts/JointBookOfRadixCheck2752.py`, and `[JointBookOfRadixCheck2752]` in `docs/reduction/replay.toml`.
  - Audited every `L.3` consumer across `origin/main` and active `L.3` branches (`Uniform2752InteriorJointLedgerBuild.lean` is the sole definition/caller of `bookOf`, fixed @ `6d36b31dc2`), and measured every sub-object and 75-pair figure that moves vs stays invariant (`16/16` `bookProfiles` groups, `48/48` `Core.masks` tables / `4,542/4,880` cells, `130/150` block-8 `rawTailStep` cells, `9,695/9,704` bands, and `75/75` pairs move by `+238,532,777` ticks from `1,970,512,257` to `2,209,045,034`, while `0/240` `Core.tail` tables, `0/150` block-9..10 `rawTailStep` totals, and `cs75` stay invariant).
- **Final Queued Item**:
  - `(4)` Reader `4.4`/`4.5` `C3` inputs & `D1/D3/D4/D8/D9` worked closure (`bramcohen/carbon-2-reader-44-45`).
