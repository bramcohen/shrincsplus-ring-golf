# Carbon-3 Live Handoff — `R.13.2.2` (Stage 2 Complete) & Queued Item 2b (`R.5.4.3.3.7` Audit + Carry Paths)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r13-posterior-kernel` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Queued Next**:
  - **Updated Item 2b — `R.5.4.3.3.7` Audit + Carry Paths**: Audit `astra-w23`'s three papers on `origin/bramcohen/astra-w23-normalized` (`NonceOfferObservation2752` @ `3d84501ce4`, `NonceTrackedSides2752` @ `5c051b67b9`, `NonceTrackedTip2752` @ `1a3a3b264d`, plus branch head `34b004757d`) and supply the carry paths through `Across` and the non-tip owner walks (Stage 1 then Stage 2).

## Latest Completed Deliverables

1. **`R.13.2.2` (Stage 1 + Stage 2 complete — `bramcohen/carbon-3-r13-posterior-kernel`)**:
   - `docs/reduction/Carbon3PosteriorKernelR13.md` + `tools/falsify_r13_posterior_kernel.py` (`4/4` suites passing in `4.141 s` `measured` over a `42,467,328`-row exact rational model).
   - Ready for `opus-w2` (`R.13.2.2` Lean) and `astra-w21` (`R.14.1` `ker_same` / `hmask` / `hfix`):
     * Concrete `unifFiberWt` with Trap E empty-fiber `(2^256)⁻¹` fallback + Lemma 5.1(iii) single-coordinate Bayes-reciprocity identity (eliminating `SPMF` / `decoded_rows` detours in `freshRowCount`),
     * `cleanTab` + `spliceMsg` + Lemma 5.4 (`decisions_off_msg` via `frame (msg r' m) = some (r', m)` vs unframed `focusedFoot` cells), decoupling `carryOf` from `R.12`,
     * Theorem 5.5 (`ker_nonneg`, `ker_sum_S` exact uniform `S`-marginal, `ker_sum_one`), Theorem 5.6 (`ker_congr_of_preserved` 1-line `ker_same` bridge for `astra-w21`),
     * Theorems 5.7–5.8 (`same'` Eqs. 1–2 via `dk_card_S` + `ReaderQuarterShift2752.fresh_card_eq`), Corollary 5.9 (`same_prefixed` for `ReaderInstalledTransport2752.transportedTuple_eq` + `liftedTransportedTuple_eq` preserving `gridPrefix`), and Theorem 5.10 (`hdead` + `freshRowCount`).
     * Cost estimate: `0–1` new Lean module (`+180` to `+270` LoC `estimated`, `+7,500` to `+11,500 B` raw source `estimated`, `0 B` binary delta `measured`, `+18` to `+40 s` Linux VM build `estimated`).
2. **`CERT.3.2.K2` (Stage 1 + Stage 2 + §3 Supplier Map complete — `bramcohen/carbon-3-cert-k2` @ `c81da63030ed496a9f483a0be8a6a289fb89fd97`)**.
3. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**.
4. **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2`, & `7.8.5.5.1` (`bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`)**.
