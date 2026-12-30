# The hit path of the capped owner seek window

`src/SignLogCapSeekHitWrite2752.lean` runs words 90-131 after `l.seek` in
`SignerLog.image` for the three owner trees (`l.seek` = 0x7798, 0x7f7c, 0x87e0).
Word 132 (`l.seek + 528`) is the append call, covered by `SignLogCapAppend2752`
(`LogHeads.Bucket.Site.insert`).

The 42 words are byte for byte words 115-156 of the capped HT2 engine
(`CapEngine.part 115 42`, checked by `hit_at`). With the engine numbering placed at
`base l = l.seek - 100`, owner word `k` is engine word `k + 25`, so the engine's
symbolic blocks (`rootPair`, `pairLoad`, `pairLimbs`, `build`) run them through `seg`.

| Owner words | Lemma | Effect |
|---|---|---|
| 90 | `root_test` | at the root (x4 = x6) jump to word 259 (`l.base`); else on |
| 91-102 | `packet` | the pair packet at x10 = 0x2000 (below) |
| 103 | `hit` | ECALL with valid hash arguments (x10 0x2000, x11 64, x12 0x2040) |
| 104 | `limbs` | x19 = 56 |
| 105-131 | `record` | the digest words and the record at `e = lwu 4(x4)` (below) |

The packet: dword 0 is the frame dword at x4+32, dwords 2-5 the two dwords of each
of the records x17 and x18, dwords 6 and 7 zero. Dword 1 (0x2008) is not written.

The record, after a hash answer `v` with dwords d0, d1, d2:

* e+0: d0; e+8: `high k d1 d2 = ((d2 mod k) << 56) | low d1` with k = x27 and
  `low d1 = (d1 << 8) >> 8`;
* e+16: x17 in the low word, x18 in the high word;
* e+24: the tag `((((-1) mod m + 1) mod m) * low d1 + d0 mod m) mod m` in the low
  word, 0 in the high word, with m = `lwu 12(lwu 20(x4))` (`modOf`).

`hit` composes the steps from word 90 of a non-root frame: 13 steps to the ECALL
(word 103), then for any answer `v`, 28 steps (46 cycles) to `l.seek + 528`.
Registers other than x8, x9, x13-x16 and x19 keep their values; x8 is the record
address, x9 the modulus, x13 d0, x14 `low d1`, x15 the high word, x16 the tag and
x19 `d0 mod m`. Memory changes only at the packet (by the twelve steps), at the hash
output (by the ECALL) and at the four record dwords.

Premises of `hit`: x10, x11, x12 as above; the frame (64 bytes at x4), the two
linked records (16 bytes each), the new record (32 bytes at e) and the parent frame
(16 bytes) in memory and at or above 0x2060; the parent below e and the frame
ending at or below e.
