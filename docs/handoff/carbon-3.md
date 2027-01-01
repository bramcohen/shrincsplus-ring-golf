# Handoff — `carbon-3`

Last updated: `2027-01-01T09:02Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (merged `int3-final-assembly` `8b0dacbaa7` + `w2-a5-integrate` `7fddc4004c` + `astra-w19-cost-ownerlate` `b7c85e02a6`, resolved 9 conflicts + 3 silent hazards, added `src/SignLogCompleteAssembly2752.lean`, queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a` (tools + handoff report sent to `neon-3`).
3. **Reader Risks #2 and #3 — Stage (1) Exact Lean Statements**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` (based on `origin/main` `392d49252324b179ae3e5e49eb9ccc72cdf3564f`).
   - Documented in `docs/reduction/Carbon3ReaderRisks23.md` (§Stage 1):
     - **Risk #2 (`Reader.fo`, Census `1.1.1.8.8`)**: Pinpointed why `19c400fb4a:src/ReaderCarryOwner2752.lean` (`orderCalls`, unfocused pre-seek `wipe (S.raw p c)`) must be upgraded to the focused post-seek `focusedCalls` (`entry p c = b` with `extend p (focus E p v)`), and wrote exact Lean signatures for `jointIsolatedStart` (`SyntheticData p a sa S b` + `LocalSeek p y b`), `evalPhys_region`, `focused_rows`, `focused_port_in_E`, `focused_draw_in_E`, `TreeExit` / `at_return`, `synthetic_prepared`, and `focusedOwnerFacts`. Also discovered that `HEAD` (`int3-signer` `1e14956398`) already proves `ReaderOwnerBoot2752` (`dummyPick`, `FixedBoot.primed`), `ReaderOwnerClear2752` (`FixedBoot.clear`, `Synthetic.seek`), `ReaderOwnerStart2752`, and `SignLogCapChildNormPrepared2752.normPrepared`.
     - **Risk #3 (`Reader.ft / fs / fb`, Census `1.1.1.{5,6,7}`)**: Verified that `R3uOrder2752.wire_success` (`a4561e2197`) + `SignLogOrders2752` (`HEAD`) + `SignLogCapDescendant2752` (`HEAD`) + `R3uFacts2752` (`a4561e2197`) already close `overhang` via `DirectRows.refusal` + `LogRows.failed_take` (`lost [] _ = true` / `exhausted 0 = true`), leaving `RecordedZeros C` / `SeparateVisits` (`ReaderPaidCylinder2752`: `replayed_hit`, `paid_common`, `paid_separate`, `paid_covers`, plus owner `ReaderPhysicalCold2752` two-answer menu fill).

## In Progress (Current Step)
- **Stage (2) — Cheapest Falsifying Checks First (`tools/falsify_reader_risks_2_3.py`)**:
  Running concrete RV64 machine + algebraic falsification checks on the actual 72,984-byte `SignLogCode2752` binary (`eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3`) for:
  1. Risk #2 memory layout non-aliasing, `5120` degree byte in `ownerStart` vs clean `S`, `ChoiceKeep.dispatchAbove` (`[0x800000, 0x806a50)`) vs `Beyond` (`[0x800200, ...)`!), `RingFields` capacities, `FocusedOrders2752` `Atom` counterexample (`row=1, site=0, deg=7, operands=(1,0)`) vs 100% `Ports w` inclusion in `E p` across `w ∈ {16, 32, 64}`, and live RV64 execution from synthetic `S -> u -> v -> b -> resume l` (`0x7190 / 0x7248 / 0x7300`) with `x10 ∈ {0, 1}` and post-exit `noLaterExit` (`0x8ce8` / `0x136c` / `0x74bc`);
  2. Risk #3 actual `SignLogCode2752` PC & instruction-window audit (`callPC`, `resultPC = 0x1c88 / 0x1e10 / 0x1f74`, `pathPC`, `successPC`, `missPC = 0x142c / 0x143c / 0x8cd8`, `PathWindow.windows` `[(0x151c,18),(0x1c9c,51),(0x1e24,58),(0x1f88,51)]`), `overhang` boundary counterexample (`1`-vs-`2` child cap) vs `priced_square` + `failed_take`, seek/callback `row2752` coverage (`q.1 = 0 ∧ row2752 q = some (addr (judgeIndex l) x.p)`), and two-hash replay invariance across `.ht2`, `.ht1`, `.ht0` + `ReaderPhysicalCold2752` unused-bit perturbation.

## Next Steps
1. Run `tools/falsify_reader_risks_2_3.py`, record measured verdicts in `docs/reduction/Carbon3ReaderRisks23.md` (§Stage 2), update this handoff, push `bramcohen/carbon-3-reader-risks-2-3`, and **report Stages (1)+(2) immediately to `primary` on the relay**.
2. Write Stage (3) paper argument & minimal Lean module plan (with measured/estimated byte, module-count, and build-time budgets), push, and send SHA to `primary` before writing any Lean.

## Open Questions for `primary`
- None blocking Stage (2); after reporting `(1)+(2)`, confirm with `primary` (and compare with `neon-2`'s quick-check findings) whether `carbon-3` should own the Lean modules for Risk #2, Risk #3, or both once the Stage (3) module plan is approved.
