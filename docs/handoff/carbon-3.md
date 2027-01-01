# Handoff — `carbon-3`

Last updated: `2027-01-01T09:38Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — APPROVED BY `primary` (`20270101T093128Z-9f54528468`)**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (`docs/reduction/Carbon3ReaderRisks23.md`, `tools/falsify_reader_risks_2_3.py`).
   - Lean implementation of our 5-module plan (`M1–M5`) routed by `primary` to `neon-2`; standing by to answer any questions from `neon-2`.
4. **Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`) — Stage (1) Exact Lean Statements COMPLETED**:
   - Branch: `bramcohen/carbon-3-reader-risks-4-6` (based on `origin/main` `392d49252324b179ae3e5e49eb9ccc72cdf3564f`).
   - Documented in `docs/reduction/Carbon3ReaderRisks456.md` (§Stage 1):
     - Mapped the exact boundary between the two already-written frameworks on `astra-w22-nonce` (`90e738c019`): Layer A (`ReaderMeasure{Factory,Match,Joint,Law}2752`) vs Layer B (`SignLogInstalledGrid{Column,Carrier}2752` + `ReaderInstalled*` + `Uniform2752NonceReaderPopulation`), and wrote exact Lean target statements for:
       * **#4 (`Factory`)**: `refine_mass`, `forwardLeaves` / `forwardLeaves_rep` (`TagInputs`), and `sourceWith` / `agreeWith` / `attachedWith` / `expandedWith` (`TransportedMember2752` on `Template.expanded`);
       * **#5 (`LocalRows`)**: `focusedCalls` / `focusedFoot` / `focused_replace` (upgrading `ReaderMeasureFoot2752.Policy` from unfocused `Owner.need` to `LocalOwnerReplace.localNeed` @ `f942b9657d` so it matches Risk #2's `Reader.fo`!) and `Template.usable_record` (simultaneous common exterior `Δ, fams, bg, tree, labels, suffix, usable` across all columns of `P.expanded (Q - 6) back`);
       * **#6 (`perm pi`)**: `decode_kernel`, `match_rows` (base-preserving eligibility permutation `π`), `columnOfCounts` + `prescribed_of_transport` (`ColumnLaw` / `Room` via overlay-swap involution), `upper_trace_fixed` / `extra_scan_fixed`, and `observation_count` (exact joint `(tag, obs)` count on `Ω := P.space (Q - 6)`).

## In Progress (Current Step)
- **Stage (2) — Cheapest Falsifying Checks First (`tools/falsify_reader_risks_4_5_6.py`)**:
  Running fast exact-rational finite-model falsification checks across all candidate pitfalls in #4, #5, #6:
  1. `F4.1`: Unequal-lift ring fibers (`2^64 = 131 * 140814840257324821 + 55` -> two distinct fiber sizes!) + `Q.decode` malformed-quarter separation (`B_p \ Q_p^valid`) + `Bottom` extra `y != 0` `Gen sk` packet freezing (`placeT = T`) + `sourceWith` transported-table trap (naive `rows u := freshRows (π u)` fails when `prepare` reads `u.val.2.2.1` instead of `tab u := (π u.val).2.2.1`!).
  2. `F5.1`: Unfocused `ReaderMeasureFoot2752.Policy.lastLayer` vs focused `focusedFoot` (`LocalOwnerReplace.localNeed`): counterexample showing changing a discarded `row=1, deg=7, ops=(1,0)` cell outside `E(p)` breaks unfocused `foot` minimization or mismatches `focusedCalls`, whereas `focused_replace` + `Template.usable_record` + `LocalPool × P.spare` carrier (`|P.spare| > 1` counterexample against bare `LocalPool`) pass 100%!
  3. `F6.1`: Live-only ticket relabelling counterexample (`ReaderPoolLaw` §1: `Pr[h=0, live]` = `1/4` vs `0`) vs `decode_kernel` + `match_rows` (`π` preserving `(raw, coin)` and matching `fresh(π e) = old e` via `Pr[L | b] = u`); non-injectivity of `z ↦ overlay A y z` when `A != univ` vs exact bijectivity & `liveCount`-preservation of the joint swap involution `(h', z) ↦ (overlay A h' z, overlay A z h')` in `columnOfCounts` + `prescribed_of_transport` + `observation_count` (including `Q = 5` / `Q >= 6` `min 4 (Q-2) + (Q-6) = Q-2` tape split)!

## Next Steps
1. Run `tools/falsify_reader_risks_4_5_6.py`, record verdicts in `docs/reduction/Carbon3ReaderRisks456.md` (§Stage 2), update this handoff, push `bramcohen/carbon-3-reader-risks-4-6`, and **report Stages (1)+(2) immediately to `primary` (copying `Census:` delta to `neon-2`)**.
2. Write Stage (3) paper argument & minimal Lean module plan (with measured/estimated byte, module-count, and check-time ranges), update handoff, push `bramcohen/carbon-3-reader-risks-4-6`, and send SHA to `primary` (and `Census:` to `neon-2`).

## Open Questions for `primary`
- None blocking Stage (2); once Stage (3) for Reader #4–#6 is pushed and reported, ask `primary` whether our math queue is empty (per `20270101T093253Z-85306bf630`: tell `primary` when done and stop).
