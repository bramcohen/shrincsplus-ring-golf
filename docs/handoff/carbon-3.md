# Carbon-3 Live Handoff — `R.5.4` Stage 2 + Full `EligiblePaid` / `offerCarry` / `offerInputs` → `orderedCache` / `winnerOrdered` Congruences Complete

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r54-goodat-upgrade` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Status**: **ALL QUEUED ITEMS COMPLETE** (`CERT.3.2.K2`, `R.13.2.2`, `R.5.4` Stage 2 audit of `astra-w23-normalized` up to `f18f98d6b4`, and the full `EligiblePaid`/`offerCarry`/`offerInputs` → `orderedTable`/`orderedCache`/`quarterExam`/`winnerOrdered` `P.mask` congruence stack for `R.14.1`, verified by `5/5` suites in `tools/falsify_r54_goodat_upgrade.py` in `1.953 s`; `CERT.3.2.7` `hkey` dropped/reassigned to `g6r7` per `primary` `20270101T205342Z-464911501a`).

## Latest Completed Deliverables

1. **Full `EligiblePaid` / `offerCarry` / `offerInputs` → `orderedTable` / `orderedCache` / `winnerOrdered` Congruences & `f18f98d6b4` Live Audit (§7 of `docs/reduction/Carbon3GoodAtNormalizedR54.md` + Suite `G5` of `tools/falsify_r54_goodat_upgrade.py`)**:
   - **Audit delta on `f18f98d6b4` (`57` new/modified `.lean` modules over `7d137fab70`, `5,281` LoC, `0` forbidden tokens)**:
     * Confirmed `astra-w23` closed `R.13.7` (`winnerAgreement`, `winnerRankEvidence`, `winnerDraw`, `winnerUpperRows` in `Uniform2752NonceWinnerRanks.lean`) **without** editing `EligiblePaid`, via `EligiblePaid.moveAway` (`firstPaid` zero-history witness on `b := fun q => if DirectGate.Direct q then g q else x.h q`) + `orderedAfterCatalog = rfl`.
     * Confirmed `7d137fab70` + `12d6ccc9c1` resolved `DirectCache.lean:140`, `DirectData.accepted` (`winnerData.accepted := fun t => s.Wins D`), and the `4` missing `[MemberTab]` files — leaving **ONLY ONE surviving pre-VM compile bug (`B1-rem`)**: `src/Uniform2752NonceMarkedPair.lean:62,66` still hardcodes `t.val.2.2.1` instead of `(MemberTab.tab t)` (imported by `WinnerRelease.lean` → `WinnerRanks.lean`!).
   - **Turnkey `R.14.1` Congruence Stack on Unmodified `f18f98d6b4` (`§7.2`, Theorems 7.1–7.5, `0` edits to `f18f98d6b4`'s `EligiblePaid`)**:
     * **Thm 7.1 & Cor 7.2**: `EligiblePaid raw h' x ↔ EligiblePaid raw h x`, `offerCarry u' p = offerCarry u p`, `F₀.start u' p = F₀.start u p`, `F₀.higher u' p = F₀.higher u p` under `keep' : Keeps G D h'`.
     * **Thm 7.3**: `U S h' = U S h`, `ordinaryZeros S h' p = ordinaryZeros S h p`, and **`orderedTable (winnerData …) F₀ u' p = orderedTable (winnerData …) F₀ u p` across ALL `p : P`** (active via `Ordered.activeObserved` + `orderedExamined` + `actualZeros`; inactive via `Ordered.inactiveObserved` + `actualZeros`).
     * **Thm 7.4 (`Trap W4` resolved)**: Even when `ordinaryVector` mutates on unexamined active quarter ranks in `freeP`, `Ordered.observeEq (orderedCovered …)` + `examinedVector` + `Snapshot.presentBranch` prove **`orderedCache d₀ F₀ u' = orderedCache d₀ F₀ u`** and **`(orderedData d₀ F₀).quarterExam u' = (orderedData d₀ F₀).quarterExam u`** (`15,552/15,552` overlay shifts verified in Suite `G5`, including `2,880` `Trap W4` mutations).
     * **Cor 7.5**: `winnerData.accepted` (`s.Wins D`) and `catalog` enter `Menu.ordinary` solely via `Deep.sign`, which `N0 Δ (N1 fams)` (`freeP`, `P.mask`) and `Ordinary.table` (`P.fixedTable` off `A`) ignore — closing `P.mask i j D u' = P.mask i j D u` for `ConcretePopulationSpec.shifted_live`.
2. **`R.13.2.2` (Stage 1 + Stage 2 complete — `bramcohen/carbon-3-r13-posterior-kernel` @ `0193e4ac5180e53bf8e4e516ba66f74c4f89282c`)**.
3. **`CERT.3.2.K2` (Stage 1 + Stage 2 + §3 Supplier Map complete — `bramcohen/carbon-3-cert-k2` @ `c81da63030ed496a9f483a0be8a6a289fb89fd97`)**.
4. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**.
