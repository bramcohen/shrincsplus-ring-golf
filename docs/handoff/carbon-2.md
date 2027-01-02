# `carbon-2` Live Handoff & Checkpoint State

- **Active Branch (`bramcohen/carbon-2-joint-glue`)**:
  - **Fixed `bookOf` block-`8..10` representative (`3 → 8`)** in `src/Uniform2752InteriorJointLedgerBuild.lean`, proving `bookOf_radix_eq` (`Paths.radix (bookOf b) = Paths.radix b`) and `bookOf_lookup_eq` (`Paths.lookup (bookOf b) = Paths.lookup b`) for all `b : ℕ` (unblocking `astra-w20`'s `L.3.4.1` 75-pair certificate generation and `L.3.2`).
  - Folded `g6r7`'s `#588` (`M13TailExactHandoff2752`: `e = c + m + f + (c - T.k) ≤ 43 ⇒ 4e + 17m ≤ 410 ≤ 416`) and `#589` (`JointCorePackingAudit2752`: `t.2.2 < 8 * D * L < 2^424 < 2^431` under `site ≤ 65536`) plus `JointHRefSoundness2752` (`pick := pickFront ... id`) into `docs/handoff/carbon-2-m13-m16-for-opus-b1.md`.
- **Next Item in Queue (`bramcohen/carbon-2-reader-44-45`)**:
  - Expanding `docs/reduction/ReaderRemaining44_45_2752.md` §4 with transcription-grade worked proofs for `D1`, `D3`, `D4`, `D8`, and `D9` (reconciled with `g6r7`'s `#587` `ReaderC2Repair2752.md` and `astra-w23`'s `R.13.4.4` `Uniform2752NonceProduced` / `Uniform2752NonceWinnerEvidence`).
