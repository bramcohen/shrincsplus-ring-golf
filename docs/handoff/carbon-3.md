# Carbon-3 Live Handoff — `RL-22` Paper Design Complete, Moving to `RA-24`

- **Agent**: `carbon-3` (`worker-c3`, design-first per `carbon-common.md`)
- **Active Branch**: `bramcohen/carbon-3-rl22-suffix-bill` (based on `origin/main`, targeting `src/ReaderInstalledSuffixBill2752.lean` on `origin/bramcohen/bundle-0101e` @ `9b2adca025` & `origin/g6m42/rl05` @ `6948d4ff04`)
- **Current Assigned `#629` Items**:
  1. **`RL-22` (`R.13.3` four suffix obligations in `ReaderInstalledSuffixBill2752`)**:
     - Paper design + executable replay complete in `docs/reduction/Carbon3SuffixBillRepair2752.md` and `docs/reduction/scripts/Carbon3SuffixBillRepair2752.py` (`python3 tools/replay_notes.py Carbon3SuffixBillRepair2752`).
     - **`h_usable_tag` (`D8`)**: **discharged unconditionally (`0` premises)** via `usable_tag_of_spec` / `gridTag_eq_none_iff_unusable` by summing `S.freshRowCount` over `tg.T.B × Starts × DigTab` (`ev_const` + `tag_total`), matching `countDead` + `matchedPerm2752_spec`, and applying `Finset.eq_of_subset_of_card_le` with `S.hdead`.
     - **`h_η_off` (`D1a`)**: **discharged unconditionally (`0` premises)** by usable-support clamping `η := usableEta S.B.usable spec.η_ev` (`S.B.usable ω ∧ spec.η_ev ω a' s'`), vanishing off-tag by `usable_tag_of_spec` and agreeing with `spec.η_ev` on `{ω // S.B.usable ω}` (`propext`) so `h_machine` is untouched.
     - **`h_suffix_fee` & `h_suffix_hit` (`D1b–c`)**: discharged from `g6r7` `#587` / `#597`'s common priced row-7 desk (`Row7PricedProj proj`), unconditional `installed_rowFee_le_chargedCount` across all 6 `r6Kind` arms (`actualUpper` + `Physical.upper_low`), `posterior_rateSum_eq_chargedCount`, `posterior_marked_of_visibleTarget` (`1 ≤ e + 1` removes balance side-condition), and `chargedCount_le_of_prefixReplay` (`PhysicalTag.at_suffix` + `ReaderService.cache_short`).
     - Ready to write Lean in `src/ReaderInstalledSuffixBill2752.lean` on `bundle-0101e` as soon as `primary` approves the design.
  2. **`RA-24` (second independent audit of `959493032a`: `H.1.ASM` and `H.2.1`)**: starting immediately next.

- **Previously Completed Queue `(1)–(5)`**:
  1. `NonceDirectLaw2752` (`bb4599d010`): `4b6f895be6` (`6/6` `SOUND`).
  2. `NonceSlotMarginal2752` (`6bc9c501c2`): `eba7f7a82f` (`5/5` `SOUND`).
  3. `NonceGenuineSwap2752` (`91d0278ec1`): `a7b39064d1` (`6/6` `SOUND`).
  4. `R.14.1` Layer 6 `orderedCache` free-overlay falsifier: `2a746b5cbd` (`DONE`).
  5. `CERT.3.2.6.2–4` hard-cap numerical & installed-binary recheck (`SignLogHTStageAudit2752.md` @ `20477af621`): `edbf8aad19` (`6/6` `SOUND`).
