# `carbon-2` Live Handoff & Checkpoint State

- **Completed Item `(1)` (`bramcohen/carbon-2-l341-pairs75` @ `eab7d5201f`)**:
  - Verified all `75 / 75` corrected-kernel (`bookOf = 8`) `PairBound` inequalities (`sum_ceil = 2,209,045,034 ≤ 2,220,768,243`, `roundedValue = some v` on `9,704 / 9,704` bands), pushed, and delivered to `astra-w22` and `primary`.
- **Completed Item `(2)` (`bramcohen/carbon-2-m13-handoff` @ `9796c15b63`)**:
  - Verified `M13` `tailExact` (`65,270` tuples, `max_d = 410 ≤ 416`), `Core.cell` packing (`27,394` cells, `< 2^424 < 2^431`), `#595` (`max(site) = 3,681`), `#602` (`ForcedOps`), and full `L.3` codebase audit (`0` Lean modules used the old shortcuts).
- **Completed Item `(3)` (`bramcohen/carbon-2-bookof-radix` @ `bbdff270ee`)**:
  - Audited every `L.3` consumer across `origin/main` and active `L.3` branches and measured every moved vs invariant figure (`9,695 / 9,704` bands and `75 / 75` pairs move by `+238,532,777` ticks from `1,970,512,257` to `2,209,045,034 ≤ 2,220,768,243`).
- **Completed Item `(4)` (`bramcohen/carbon-2-reader-44-45` from `origin/main`)**:
  - Updated `docs/reduction/ReaderRemaining44_45_2752.md` (§6 worked closure), `docs/reduction/scripts/ReaderRemaining44_45Check2752.py` (`29,502` checks PASS in `< 1s`), and `[ReaderRemaining44_45Check2752]` in `docs/reduction/replay.toml`, folding in `#580`, `#584`, `#587`, `#597`, `#598`, `#605`, and full Lean-transcribable closures of `D1`, `D3`, `D4`, `D8` (`usable_tag_of_perm` 6-line proof + mathematical proof that gating `fee` cannot drop `h_usable_tag`), and `D9` (exact `(i)` vs `(ii)` checklist leaf mapping).
