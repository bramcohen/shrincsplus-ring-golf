# Carbon-3 Live Handoff — `R.13.2.2` (Stage 1 Ready, Stage 2 In Progress) & `CERT.3.2.K2` (Complete + §3 Supplier Map)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r13-posterior-kernel` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Active Queue**:
  1. **`R.13.2.2` (`bramcohen/carbon-3-r13-posterior-kernel`)**: Stage 1 complete (`docs/reduction/Carbon3PosteriorKernelR13.md`); Stage 2 (complete Lean-ready worked proofs for `w2` + `tools/falsify_r13_posterior_kernel.py`) next.
  2. **Updated Item 2b — `R.5.4.3.3.7` Audit + Carry Paths**: Audit `astra-w23`'s three papers on `origin/bramcohen/astra-w23-normalized` (`NonceOfferObservation2752` @ `3d84501ce4`, `NonceTrackedSides2752` @ `5c051b67b9`, `NonceTrackedTip2752` @ `1a3a3b264d`) and supply the carry paths through `Across` and the non-tip owner walks (Stage 1 then Stage 2).

## Latest Completed Deliverables

1. **`R.13.2.2` Stage 1 (`bramcohen/carbon-3-r13-posterior-kernel`)**:
   - `docs/reduction/Carbon3PosteriorKernelR13.md` (Stage 1):
     * Full interface audit against `86ab626b84` (`ReaderConcreteColumn2752.md`, `ReaderQuarterShift2752`, `ReaderConcreteKernel2752`, `ReaderMenuMaskStable2752`, `ReaderConcretePopulation2752`, `ReaderInstalledTransport2752`).
     * Caught 3 new implementation traps before Lean coding: **Trap E** (`Alias29ColumnRandom.unifFiber` falls back to `(2^256)⁻¹` uniform on empty `Option Answer` fibers — omitting `(2^256)⁻¹` breaks `sfDraw` and `ker_sum_one`), **Trap F** (`Bank.book` contains `msg r' m`, so `F_msg`-invariance of `decisions hb C` must route through unframed `focusedFoot` where `frame d.val = none` via `focused_replace` + `Replacement.mask_eq`, and `cleanTab` decouples `carryOf` from `R.12`), and **Trap G** (`same'` on `Fin dk.N` + `same_prefixed` on `Tp (min 4 (Q - 2)) × Fin dk.N` + `liftedTransportedTuple_eq` for `liftedMemberTab2752` and `astra-w21`'s `hmask`/`hfix` + 1-line `ker_congr_of_preserved` for `ker_same`).
     * Cost estimate: `0–1` new Lean module (`+180` to `+270` LoC `estimated`, `+7,500` to `+11,500 B` raw source `estimated`, `0 B` binary delta `measured`, `+18` to `+40 s` Linux VM build `estimated`).
2. **`CERT.3.2.K2` (Stage 1 + Stage 2 + §3 Supplier Map complete — `bramcohen/carbon-3-cert-k2` @ `c81da63030ed496a9f483a0be8a6a289fb89fd97`)**:
   - `docs/reduction/Carbon3KeygenTopK2.md` + `tools/falsify_cert_k2.py` (`3/3` suites passing in `0.392 s` `measured`) + §3 supplier/checklist map for `astra-w20` (`top_price` = `SignLogCapMeterPrice2752.common_price` at `609051 / 7299987591`; `how` = `SignLogCapOwnerClose2752.owner`; `OwnerStart.Walk` = `CERT.8.2.ASM` `Reserve.WalkAtTop`).
3. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**.
4. **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2`, & `7.8.5.5.1` (`bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`)**.
