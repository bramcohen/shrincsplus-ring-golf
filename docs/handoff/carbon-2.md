# `carbon-2` Live Handoff & Checkpoint State

- **Completed Item `(1)` (`bramcohen/carbon-2-l341-pairs75` @ `eab7d5201f`)**:
  - Verified all `75 / 75` corrected-kernel (`bookOf = 8`) `PairBound` inequalities (`sum_ceil = 2,209,045,034 ≤ 2,220,768,243`, `roundedValue = some v` on `9,704 / 9,704` bands), pushed, and delivered to `astra-w22` and `primary`.
- **Completed Item `(2)` (`bramcohen/carbon-2-m13-handoff` from `origin/main`)**:
  - Added `docs/reduction/JointM13Handoff2752.md`, `docs/reduction/scripts/JointM13HandoffCheck2752.py`, and `[JointM13HandoffCheck2752]` in `docs/reduction/replay.toml`.
  - Folded `#586`, `#588` (`tailExact` `4e + 17m ≤ 410 ≤ 416`, `65,270` tuples checked), `#589` (`Core.cell` `t.2.2 < 8 * D * L < 2^424 < 2^431` under `site ≤ 65536`, plus `2^421` falsifier and `27,394` worst-case capped cells), `#595` (`max(site) = 3,681` across `1,707,904` selected arrival prices), and `#602` (`ForcedOps` `7 ≤ k.val + day`), and confirmed via full `L.3` codebase grep across all branches that **zero** Lean modules in `src/` ever used the old `533`-valuation divisor or `2^421` bound.
- **Remaining Ordered Queue**:
  - `(3)` `bookOf` radix consumer & moved-figures audit (`bramcohen/carbon-2-bookof-radix`),
  - `(4)` Reader `4.4`/`4.5` `C3` inputs & `D1/D3/D4/D8/D9` worked closure (`bramcohen/carbon-2-reader-44-45`).
