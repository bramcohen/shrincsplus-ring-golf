# Carbon-3 Live Handoff — `RA-24`, `RA-38`, `RA-42`, `RA-43` & `RL-22` Comparison Complete

- **Agent**: `carbon-3` (`worker-c3`, design-first per `carbon-common.md`)
- **Completed `#629` Items This Session**:
  1. **`RA-24` (`959493032a` `H.1.ASM` & `H.2.1` 2nd audit)**: `bramcohen/carbon-3-ra24-heavy-audit` @ `f8381f5733827c748cecc275753babcf5fc431fc` (`8/8` `SOUND`, `0` banned tokens across `184` files, `237/237` `Alias29.Streams.decode` streams verified in Python).
  2. **`RA-38` (`f758d97a12` `RL-26` source-gate cleanup audit)**: `bramcohen/carbon-3-ra38-source-gate-audit` @ `7757683c815fcfe5224341dc730777b4dc2dbff5` (`22/22` files `SOUND`, `0` broken importers, `0` remaining `sorry`/`syntax`/`admit` tokens, `+27 B` raw delta measured).
  3. **`RA-42` (`6468d8290b` `RL-21` 75-pair `PairBound` certificate vs `eab7d5201f`)**: `bramcohen/carbon-3-ra42-pairs75-audit` @ `563c2bf25eca2e304dc27324d86d562ed5537794` (`7/7` `SOUND`, `75/75` inequalities & `cs75` ceilings match `eab7d5201f`, `75/75` exact rationals match `weight_<k>_<q>`, `0` `native_decide`, `0` banned tokens, `139,399 B` raw measured across `28` Lean files).
  4. **`RA-43` (`7b762d4688` `RL-22` `R.13.3` row-7 suffix bill audit & comparison vs `f6d3747381`)**: `bramcohen/carbon-3-ra43-row7-suffix-audit` (`rowFee_r6Row_le_card_floorQ` & `row7_covers` **`SOUND`**; `remainingReaderHypotheses_of_row7_winner` **`CONDITIONAL`**, leaving 4 non-desk premises `h_fresh_some`, `h_η_usable`, `h_step_count`, `h_vis_mark`; `0` banned tokens, `29,759 B` raw measured. `neon-1` `7b762d4688` is further along in Lean code, whereas `carbon-3` `f6d3747381` closes `h_fresh_some` and `h_η_usable` unconditionally with `0` premises and proves `r6ActiveSet ⊆ installedChargedAsks`).

- **Previously Completed Queue `(1)–(5)`**:
  1. `NonceDirectLaw2752` (`bb4599d010`): `4b6f895be6` (`6/6` `SOUND`).
  2. `NonceSlotMarginal2752` (`6bc9c501c2`): `eba7f7a82f` (`5/5` `SOUND`).
  3. `NonceGenuineSwap2752` (`91d0278ec1`): `a7b39064d1` (`6/6` `SOUND`).
  4. `R.14.1` Layer 6 `orderedCache` free-overlay falsifier: `2a746b5cbd` (`DONE`).
  5. `CERT.3.2.6.2–4` hard-cap numerical & installed-binary recheck (`SignLogHTStageAudit2752.md` @ `20477af621`): `edbf8aad19` (`6/6` `SOUND`).
