# Handoff — `carbon-3`

Last updated: `2027-01-01T09:50Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — APPROVED BY `primary` (`20270101T093128Z-9f54528468`)**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (`docs/reduction/Carbon3ReaderRisks23.md`, `tools/falsify_reader_risks_2_3.py`).
   - Lean implementation of our 5-module plan (`M1–M5`) routed by `primary` to `neon-2`; standing by to answer any questions from `neon-2`.
4. **Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`) — Stages (1) AND (2) COMPLETED**:
   - Branch: `bramcohen/carbon-3-reader-risks-4-6` (Stage 1 SHA: `210d7fbc33fc52e806133ca18ae608100e194085`).
   - **Stage 1 (`docs/reduction/Carbon3ReaderRisks456.md` §Stage 1)**: Exact Lean target statements for #4 (`refine_mass`, `forwardLeaves` / `forwardLeaves_rep`, `sourceWith` / `agreeWith` / `attachedWith` / `expandedWith`), #5 (`focusedCalls` / `focusedFoot` / `focused_replace`, `Template.usable_record`), and #6 (`decode_kernel`, `match_rows`, `columnOfCounts`, `prescribed_of_transport`, `upper_trace_fixed`, `extra_scan_fixed`, `observation_count`).
   - **Stage 2 (`tools/falsify_reader_risks_4_5_6.py` + `docs/reduction/Carbon3ReaderRisks456.md` §Stage 2)**:
     - `8/8` exact-rational falsification checks PASS in `0.281 s` (`F4.1–F4.3`, `F5.1–F5.2`, `F6.1–F6.3`):
       * **Verdict**: All three risks (#4, #5, #6) **HOLD** via the `PoolTransport` (`match_rows` `π` + `sourceWith` `tab u := (π u.val).2.2.1` + `columnOfCounts` + `prescribed_of_transport`) route on `Ω := P.space (Q - 6)`, **provided three concrete traps caught in Stage 2 are respected**:
         1. **Trap #1 (`u.val.2.2.1` untransported table read)**: `eligible F T a D R e` depends only on old ticket `e.1`, whereas real usability depends on `h = e.2.2.1`. Leaving `u.val.2.2.1` untransported in `prepare` / `compiled` falsifies `agree` and `Uniform2752NoncePoolReadout.Room`. Exact grep on `90e738c019` measured **16 files** (`5` `ReaderInstalled*` + `11` `Uniform2752Nonce*`, `0` `SignLogInstalledGrid*`) reading `u.val.2.2.1` directly (vs `40+` files if changing `Member` eligibility via `NonceFreshCarrier2752`).
         2. **Trap #2 (unfocused `ReaderMeasureFoot2752.Policy` vs Risk #2 `focusedCalls`)**: Unfocused `Owner.need` fails invariance under non-`E(p)` leaf edits (`row=1, site=0, deg=7, ops=(1,0)`), whereas upgrading to `LocalOwnerReplace.localNeed` (`f942b9657d`) gives `focused_replace` matching Risk #2 (`Reader.fo`).
         3. **Trap #3 (`× P.spare` carrier & `FF` suffix `d`)**: Bare `LocalPool` fails whenever `|P.spare| > 1`, and `FF` cannot condition on suffix `d` when `|Tp n| > 1` (whereas `CM` retains `d` and `Template.fibres` resamples `(free_words, suffix)` jointly).

## In Progress (Current Step)
- Commit and push Stage (2) to `origin/bramcohen/carbon-3-reader-risks-4-6`, report Stages (1)+(2) immediately to `primary` (copying `Census:` delta line to `neon-2`), then write and push **Stage (3) — Concise Paper Argument and Minimal Lean Module Plan**.

## Next Steps
1. Push Stage (2) commit and send immediate Stage (2) report to `primary` and `Census:` delta line to `neon-2`.
2. Write Stage (3) (`## Stage 3 — Paper Argument and Minimal Lean Module Plan`) with measured/estimated byte, module-count, and check-time ranges in `docs/reduction/Carbon3ReaderRisks456.md`, update `docs/handoff/carbon-3.md`, push `bramcohen/carbon-3-reader-risks-4-6`, and report branch + 40-char SHA to `primary` (and `Census:` line to `neon-2`).

## Open Questions for `primary`
- None blocking Stage (3); after reporting Stage (3), confirm with `primary` whether our math queue is empty (per `20270101T093253Z-85306bf630`: tell `primary` when done and stop).
