# Carbon-3 Live Handoff — `CERT.3.2.K2` (Stage 2 Complete) & `CERT.3.2.6.1–4` (Stage 2 Complete)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-cert-k2` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Queued Next**:
  - **(a) `R.13.2.2`**: Concrete posterior kernel `K` and `Φ_S`, plus per-base count equality `same` (Eqs. 1–2), feeding `R.14.1` (`astra-w21-r14-column` @ `86ab626b84`) and `ReaderInstalledTransport2752.transportedTuple_eq` (Stage 1 then Stage 2).
  - **(b) `R.5.4.3.3.7`**: `GoodAt` upgrade through `AcrossBudget` for deterministic normalized observation (`astra-w23-normalized` @ `3d84501ce4`, `NonceOfferObservation2752`) + confirmation of `higher := fun t p => ∃ x, EligiblePaid ... p x` (Stage 1 then Stage 2).

## Latest Completed Deliverables

1. **`CERT.3.2.K2` (Stage 1 + Stage 2 complete — `bramcohen/carbon-3-cert-k2`)**:
   - `docs/reduction/Carbon3KeygenTopK2.md` + `tools/falsify_cert_k2.py` (`3/3` suites passing in `0.152 s` `measured`).
   - Direct wiring into `opus-d1`'s `SignLogCapMomentTraceData2752.lean`:
     * `topTree sk := Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk`, `hashOfView kv := extend D ∅ (fun q => (kv q).getD 0)`, `treeK sk := keyedView (treeF sk) (topTree sk)`, `markK sk := keyedView (markF sk) (topTree sk)`.
     * **Lemma 2.1 (`hashOfView_agree`)**: requires **zero** `keyRead ⊆ D` hypothesis because both `hashOf x` and `hashOfView (keyView top x)` use `extend D ∅` (returning `0` off `D`).
     * **Theorem 2.5 & Corollary 2.6 (`top_packed_at_keyedView`)**: uses `signer_seek.arrival` + `walk` (retaining `o = none → t.getReg .x10 = 0` from `TopReturn2752.Code.finish`) + `top_path` + `calls_root` to produce `LivePath` to `treeK sk x` and `PackedTopBack z (treeK sk x) (markK sk x) (treeK sk x)` unconditionally on both hit (`x10 ≠ 0`) and miss (`x10 = 0`).
     * **Lemma 2.7 (`LivePath.retarget_fixedSegment`) & Theorem 2.8 (`keyed_witness_2752`)**: retargets any §7.7 `609051 / o` top `FixedSegment` ending at `0x1010` onto `PackedTopBack z (treeK sk x) (markK sk x)` while preserving `(609051, o)`, and instantiates parametric `CountedSupply` and `OwnerWithDecode` (`0` binary bytes `measured`; `1` module, `80–120` LoC `estimated`, `15–30 s` VM build `estimated`).
     * **§3 Supplier & Checklist Map (`astra-w20` query)**: `top_price` is already proved unconditionally at `o = 7299987591` in `SignLogCapMeterPrice2752.common_price` (`opus-b1-walk-main` @ `96227071a8` / `CERT.8.ASM` @ `49d6ba9366`); `how` (`OwnerWithDecode`) reduces on base via `SignLogCapOwnerClose2752.owner` (`7.7.3.3.1`); `OwnerStart.Walk` is existing checklist leaf `CERT.8.2.ASM` (`SignLogCapTotalTermination2752.walk_at_top_of_edges` proving `Reserve.WalkAtTop`, which takes the retargeted `PackedTopBack` segment at `(609051, 7299987591)`).
2. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**:
   - `docs/reduction/Carbon3StageCoupling.md` + `tools/falsify_stage_coupling.py` (`6/6` suites passing in `0.387 s` `measured`); `neon-1` writing `hcouple` from it.
3. **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2` (`resultAcross`), & `7.8.5.5.1` (`Carbon3HTRootHeadroom785.md`)**:
   - `bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`.
4. **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned `Φ_ord`)**:
   - `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (compiled @ `669911cfd7`).
