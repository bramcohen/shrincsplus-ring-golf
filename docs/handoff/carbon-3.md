# Handoff — `carbon-3`

Last updated: `2027-01-01T16:05Z`

## Active Assignment (`20270101T154745Z-5eacbaa33b` from `primary`)
- **Task**: Reader `RemainingReaderHypotheses` (2), Census `1.1.1.13.1–2` (Stage 4): concrete posterior-kernel `K` and 2,752-byte `MenuSource` / `DirectCache.directSource` row instantiation of `N3`, `N4`, and `N5b` on `neon-2-reader-456` (`e6fcacf71b`), proving Eqs. (1)–(2) (`same`), `rowCount`, `count`, `transfer`, and `liveCount` stability from `N2`.
- **Branch**: `bramcohen/carbon-3-reader-hyp2-kernel` (based on `origin/main` `392d49252324b179ae3e5e49eb9ccc72cdf3564f`).
- **Delivery Stages**:
  1. **Stage 1 — Approach, Traps Caught, & Estimates**: COMPLETED in `docs/reduction/Carbon3ReaderHyp2Kernel.md` (§Stage 1); pushing and reporting to `primary` (and `Census:` delta to `neon-2`) now.
  2. **Stage 2 — Worked Paper Proof + Falsification Script (`tools/falsify_reader_hyp2_kernel.py`)**: NEXT (starting immediately after Stage 1 push & report).

## Key Stage 1 Findings (`docs/reduction/Carbon3ReaderHyp2Kernel.md`)
- Caught & resolved 4 concrete coupling traps against `e6fcacf71b` (`neon-2-reader-456`) and `2e6279743a` (`DirectCache`):
  1. **`stripPrefix`-lifted `π`**: `matchedPerm2752` must be built on `Rows tg.T a D R'` (`R' = Fin N`) and lifted via `stripPrefix` (`id` on `Tp (min 4 (Q - 2))`), with `tagRow := tagRow_fresh ∘ π'` and `obsHead := obsHead_fresh ∘ π'`, keeping `gridPrefix` independent and making `¬ Usable ω ⟹ tagRow = none` (`idle`) automatic.
  2. **Zero-edit `N1` + frame Bayes `rowCount`**: Putting `(coinSample a).law × sfDraw dec_l` in `sel l` and uniformly sampling dummy `(sk_dummy, x_msg_dum)` in `K` while reading `H_obs := rawH dec_l (h_phys|_{F_msg})` directly from `h_phys|_{F_msg}` (`F_msg` low byte `3`, disjoint from `Bank.book`) yields exact `rowCount` (`tg.T.w b * Pr[r] * Pr[H]`) via `Uniform2752ReaderDecodedRows.decoded_rows` with `0` edits to `N1`, `N7`, or `Uniform2752ReaderInputs2752`.
  3. **Quarter-base shift involution `Φ_S`**: Swaps `(0, 0)`-base `paidFocusedCalls` quarter addresses with `Z_p(S, mask h) = ordinaryZeros S (mask h) p` physical `Menu.Q` quarter addresses; bijective on `Tables D` for each `S`, making `same` (Eqs. 1–2) a 5-line cardinality identity.
  4. **Genuine `(S, salt)` overwrite `physical` & 7-layer `liveCount` stability**: `physical i j e` installs `(raw, S_of s, salt_of s)` over `e.2.2.1` (matching `Q_fresh.fixedTable` off `mask` and `original` in distribution via `allRows`), and `labels_eq` + `Φ_S` + `N2` (`focused_replace`, `focusedFoot_same`, `extra_scan_fixed`) + constant `DirectGate.Direct` proves `liveCount` stability on `directRows` (`DirectCache.lean:112` updated to `MemberTab.tab t`).
- **Estimate (`K0–K4`)**: `+5` modules (`1` ported `4,938 B` `measured` + `4` new `22,000–30,600 B` `estimated` = `27,000–35,700 B` `estimated` total, `50–100 s` `estimated` VM check time, `0` edits to `N1–N7`).

## Previously Completed & Approved Branches
1. `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346`
2. `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`
3. `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (implemented by `neon-2` in `M1–M5`)
4. `bramcohen/carbon-3-reader-risks-4-6` @ `875d77c41b4223a123a090886c0025e4b8bd18ce` (implemented by `neon-2` in `N1–N7` on `e6fcacf71b`)
