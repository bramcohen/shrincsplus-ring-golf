# Sliced 13-step fresh root descent into a stopped interpreter prefix (2,752 bytes)

Check script: `docs/reduction/scripts/SignLogCapFreshDescend2752.py`.

## 1. Approach: punctured 18-word code slice under `CapSeekWindow`

`CapSeekWindow im base` (`SignLogCapFreshDraw2752`) assumes `CodeAt im (loc base 0) (part 0 1)`,
`CodeAt im (loc base 6) (part 6 27)`, and `CodeAt im (loc base 51) (part 51 4)`, leaving words
`1..5` unconstrained because `TopSeek.code`, `middleCode`, and `ownerCode` differ at word `3`.

To bound every pre-step PC of the 13-step fresh root descent without requiring `im` to match a
fixed word at index `3`, `SignLogCapFreshDescend2752` constructs the punctured 18-word slice
`descendSlice base` carrying `descendWords = part 0 1 ++ List.replicate 5 0 ++ part 6 12` at
`base` and zeros below `base`. Because `decodeInstruction 0 = none`, any valid fetch from
`descendSlice base` must hit either index `0` (matching `im` via `c.atRoot`) or an index in
`6..17` (matching `im` via `CodeAt.sub c.atJoin 0 12`), and therefore satisfies
`base.toNat <= u.pc.toNat < base.toNat + 4 * 18`.

## 2. Estimate

- **Step and cycle count:** `13` ordinary single-cycle RISC-V instructions (`13` steps, `13`
  cycles, zero `ECALL`s): `rootTest` (`1` step at word `0`), `children` (`9` steps at words
  `6..14`), `batchTest` (`1` step at word `15`), and `descend` (`2` steps at words `16..17`),
  returning to `t.pc = base` with `x4 = x9 = drawChild rootAddr step`,
  `x8 = peerChild rootAddr step`, `x13 = step`, `x14 = step % 2`, `x16 = 0`, `Kept s t`,
  `RootState t rootAddr step`, and `word t rootAddr 28 = 0`.
- **PC band and cut clearance:** every visited pre-step PC lies in
  `{base + 4 * k | k in {0, 6..17}}`, strictly inside `[base, base + 72)` (`4 * 18` bytes). Across
  all six paid seek sites (`0x3954`, `0x4428`, `0x4f2c`, `0x7798`, `0x7f7c`, `0x87e0`), `[base,
  base + 72)` is disjoint from every lower `Offers.boundary` PC and `Issue.ownerStop`.

## 3. Math and Lean interface

Inducting over `Steps (descendSlice base) s n cyc t` lifts each fetched ordinary step via
`Issue.Prefix.ordinary` and `Issue.Prefix.trans` (`SignLogUntilPrefix2752`) whenever
`free : forall u, base.toNat <= u.pc.toNat -> u.pc.toNat < base.toNat + 4 * 18 -> not (stop u)`
and `limit : base.toNat + 4 * 18 < 2 ^ 64` hold, yielding `root_fresh_descend_prefix` with
`Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix im hsh stop s t 13` in place of
`Steps im s 13 13 t`.
