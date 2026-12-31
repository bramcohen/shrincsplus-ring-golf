# Fresh root draws, descendant subtree freeze and half-step advance in the capped signer

## Approach

In the 80-word capped `2,752`-byte failure-log signer (`docs/reduction/Uniform2754WorkerThreeLogCap2752.md`),
each of the six paid Wagner trees (HT0, HT1, HT2 at root frame `0x92040`, and the three owner widths
at root frame `0x101040`) replaces word `38` of its `_read` loop (`loc base 38`, the root partner scan
entry) with `jal x1, 0x3c18` (`_scan`), while leaving words `0` (`rootTest`), `6..32` (`children`,
`batchTest`, `descend`, `parent`, `starts`), and `51..54` (`increment`) unchanged.

At half-step `step` (`step = 2j` for a left draw, `step = 2j + 1` for a right draw), a fresh root state
has `x4 = x6 = rootAddr`, `x7 = 0`, `LEFT = rootAddr + 64`, `STEP = step`, and `CUR = 0`. Proving the
full per-half-step alternating bucket traversal requires four transitions and a subtree-freeze invariant:

1. **Fresh root descent (`base → base`, `13` steps):** when `CUR = 0`, the root branches past `live`
   and `batch` to `descend`, setting `x4 = drawChild rootAddr step = rootAddr + 64 + 64 · (step mod 2)`
   with memory unchanged.
2. **Binary-heap descendant partition and sibling freeze:** every nonroot heap index `m ≥ 2` belongs to
   exactly one of the two disjoint root-child subtrees `InSubtree 2 m` or `InSubtree 3 m`, and
   `m / 2 = 1 ↔ m = 2 ∨ m = 3`. Consequently, deeper descendants (`m ≥ 4`) have `PARENT ≠ x6` and take
   the immediate non-indexed returns in `_scan` (`0x3c18`) and `_append` (`0x3c54`), while direct child
   `c = 2 + (step mod 2)` modifies only its own subtree frames, unwritten record slots `≥ step / 2`,
   and its own `128`-bucket head/link structure—freezing the root frame (`STEP = step`, `CUR = 0`), the
   opposite child `peerChild rootAddr step`, all opposite-child records and bucket chains, and all
   earlier records `< step / 2` of `drawChild`.
3. **Direct-child return into fresh root bucket scan (`loc base 18 → loc base 38`, `15` steps):** when
   `drawChild` finishes inserting record `step / 2` and jumps to `loc base 18`, `parent` (`6` steps) and
   `starts` (`9` steps) restore `x4 = rootAddr`, `x8 = peerChild`, `x9 = drawChild`, `x13 = step`,
   `x14 = step mod 2`, and `x20 = START(drawChild) + 32 · (step / 2)` at `loc base 38` (`callPC`) with
   `CUR = 0`, so `_scan` selects `LIMIT(peerChild) + 4 · label(x20)` (the fresh bucket head) while
   keeping `x13 = step`. On a resumed scan (`CUR ≠ 0`), the `19`-step reload from `base` to
   `loc base 38` likewise sets `x13 = step`.
4. **Bucket-exhaustion half-step advance (`loc base 51 → base`, `4` steps):** when `_scan` drains the
   selected bucket and returns to `(x1 + 48) & ~1 = loc base 51`, `increment` writes `step + 1` to
   `STEP` (`rootAddr + 24`), clears `CUR := 0` (`rootAddr + 28`) in the same `64`-bit doubleword,
   leaves every doubleword `a ≠ rootAddr + 24` untouched, and jumps back to `base` in `RootFresh` at
   `step + 1`.

## Estimate

* Fresh root descent (`base → base` with `x4 = drawChild`): `1 + 9 + 1 + 2 = 13` steps and `13` cycles.
* Direct-child return and lazy range setup (`loc base 18 → loc base 38`): `6 + 9 = 15` steps and `15` cycles.
* Resumed root reload (`base → loc base 38` with `CUR ≠ 0`): `1 + 9 + 9 = 19` steps and `19` cycles.
* Bucket-exhaustion advance (`loc base 51 → base`): `4` steps and `4` cycles, modifying only the single
  doubleword at `rootAddr + 24` (`0x92058` on lower trees, `0x101058` on owner trees).
* Both root frame bases satisfy `rootAddr mod 128 = 64` (`0x92040 = 128 · 4672 + 64`,
  `0x101040 = 128 · 8224 + 64`), so `drawChild rootAddr step ^^^ 64 = peerChild rootAddr step` holds
  uniformly for both lower and owner heaps and both parities of `step`.

## Proof

Define `CapSeekWindow im base` by the three unchanged slices `CodeAt im base (TopSeek.part 0 1)`,
`CodeAt im (TopSeek.loc base 6) (TopSeek.part 6 27)`, and
`CodeAt im (TopSeek.loc base 51) (TopSeek.part 51 4)`. Prove that `TopSeek.Shared im base` and any
33-word front slice paired with the 4-word advance slice instantiate `CapSeekWindow im base`.

For any `rootAddr` with `rootAddr.toNat % 128 = 64` and `rootAddr.toNat + 192 ≤ MEMORY_BYTES`, prove
`drawChild_xor_64 : drawChild rootAddr step ^^^ 64 = peerChild rootAddr step` by splitting on
`step % 2 ∈ {0, 1}` and using `((128 * q + 128) ^^^ 64) = 128 * q + 192`. Run `rootTest`, `children`,
`batchTest`, and `descend` on `CapSeekWindow` to obtain `root_fresh_descend`; run `parent` and `starts`
to obtain `child_return_fresh_scan`; run `rootTest`, `children`, and `starts` under `CUR ≠ 0` to obtain
`reload_resumed_with_step`; and run `increment` at `loc base 51` using `WordMem.replaceWord32` /
`extractWord32` to read back `STEP = step + 1`, `CUR = 0`, unchanged root offsets `{0, 4, 8, 12, 16, 20}`,
and `t.getMem a = s.getMem a` for `a ≠ rootAddr + 24`, closing `advance_half_step` into
`RootFresh t rootAddr (step + 1)`.

For the descendant invariant, define `InSubtree anc m` inductively by `refl` and binary child steps
`2 * k` and `2 * k + 1`. Prove by strong induction on `m` that `{m | 2 ≤ m}` partitions disjointly into
`InSubtree 2 m` and `InSubtree 3 m`, that `m / 2 = 1 ↔ m = 2 ∨ m = 3` for `2 ≤ m`, and that
`DescendantFrozen` transports `RootFresh`, `peerChild` frame fields (`START` and `LIMIT`), earlier
drawn records `< step / 2`, and arbitrary peer-protected memory across the child subtree execution.

## Lean

`src/SignLogCapFreshDraw2752.lean` proves `CapSeekWindow.of_shared`, `CapSeekWindow.of_front_adv`,
`drawChild_xor_64`, `root_fresh_descend`, `InSubtree.le`, `inSubtree_iff_parent`,
`subtree_two_three_disjoint`, `subtree_two_or_three`, `parent_eq_one_iff`,
`DescendantFrozen.rootFresh`, `DescendantFrozen.peerFields`, `DescendantFrozen.earlierRecord`,
`child_return_fresh_scan`, `fresh_draw_cycle`, `reload_resumed_with_step`, `advance_half_step`,
`lower_root_valid`, and `owner_root_valid`. The companion script
`docs/reduction/scripts/SignLogCapFreshDraw2752.py` checks all six paid-tree instruction windows,
root/child XOR identities, and binary-heap subtree partitions.
