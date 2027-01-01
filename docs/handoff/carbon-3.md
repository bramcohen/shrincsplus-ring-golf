# Handoff — `carbon-3`

Last updated: `2027-01-01T09:23Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 and #3 — Stage (1) Exact Statements + Stage (2) 12-Check RV64 Falsification Suite COMPLETED**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3`
   - Docs: `docs/reduction/Carbon3ReaderRisks23.md` (§Stage 1 & §Stage 2)
   - Reproducible falsification script: `tools/falsify_reader_risks_2_3.py` (12/12 checks PASS in 14s on `SignLogCode2752` `eb9d8170...`, no Lean/Lake invoked).
   - **Stage (2) Key Verdicts**:
     - **Risk #2 (`Reader.fo`, Census `1.1.1.8.8`) — HOLDS**:
       * Caught 3 design traps: (`F2.2`) `Beyond` omits `[0x800000, 0x800200)` (`22` choice slots) -> must use `ChoiceKeep.dispatchAbove`; (`F2.4`) `Atom(row=1, site=0, deg=7, ops=(1,0))` fails `E p` -> must restrict reads to `OwnerLayer.fixedPorts zeroInputs (height p)` (`19,712` port templates, 100% in `E p`) + `hdr.draw` and bridge via `evalPhys_region` / `focused_rows`; (`F2.5`) `ReaderOwnerStart2752.ownerStart` writes nonzero `0x0603000007010000` to `mem[5120]` -> must use direct synthetic `S` (`ReaderNormalizedStart2752` §1 + `ReaderSyntheticPrepared2752` §1) so `b.getMem 5120 = 0`, `LocalSeek p y b`, and `SyntheticData p 0 0 S b` hold simultaneously.
       * Verified live RV64 execution across heights `4, 5, 6` (`w = 16, 32, 64`): `7,346 / 14,266 / 28,099` setup steps (`0` hashes, exact `28,099` ceiling at height `6`) -> `b in {0x7798, 0x7f7c, 0x87e0}` (`slots = 1,150,000`) -> `0x7190 / 0x7248 / 0x7300` (`x10 = 1` on `win@0, win@13`; `x10 = 0 -> 0x8ce8` on `lose@14`; `0` post-exit re-entries).
     - **Risk #3 (`Reader.ft / fs / fb`, Census `1.1.1.{5,6,7}`) — HOLDS**:
       * **Overhang (`1.1.1.{5,6,7,8}.7`) ALREADY CLOSED IN LEAN**: `SignLogOrders2752` (`HEAD`) + `SignLogCapDescendant2752` (`HEAD`) + `R3uOrder2752.wire_success` (`a4561e2197`) + `R3uFacts2752` (`a4561e2197`) + `ReaderOwnerIssue2752.ownerOfOrders` (`37e1044fca`, in `int3-signer`) already route the overhang through `Alias29Refusal.lost [] _ = true` + `LogRows.failed_take` without needing unrestricted sub-join `oldCap` bounds.
       * **Paid cylinders (`1.1.1.{5,6,7}.8.4`, `ReaderPaidCylinder2752`) HOLD**: all `178` `PathWindow.windows` instructions match `Signer.image` bit-for-bit on `SignLogCode2752` and miss `resultPC = {0x1c88, 0x1e10, 0x1f74}`; 100% of post-builder `FinishRun` queries (`1,557 / 6,136 / 1,043`) lie in `PaidCell`; dry continuations (`5,422 / 6,040 / 5,353` steps to `0x1d68 / 0x1f0c / 0x2054`) never revisit `resultPC`; 3-start / 2-hash replay and `ReaderPhysicalCold2752` unused-bit perturbation (`799` owner queries) pass 100%.

## In Progress (Next Step)
- **Stage (3) — Concise Paper Argument & Minimal Lean Module Plan** (with measured/estimated byte, module-count, and check-time ranges) in `docs/reduction/Carbon3ReaderRisks23.md` (§Stage 3), pushed immediately after reporting Stage (1)+(2) to `primary` and copying the `Census:` delta line to `neon-2`.

## Open Questions for `primary`
- After reviewing Stage (1)+(2) and comparing with `neon-2`'s quick checks, confirm module split / ownership before any Lean is written.
