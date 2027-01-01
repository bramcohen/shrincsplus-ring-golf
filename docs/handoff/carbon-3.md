# Carbon-3 Live Handoff — `CERT.3.2.K2` (Stage 1) & `CERT.3.2.6.1–4` Stage Coupling (Stage 2)

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-cert-k2` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Latest Deliverables**:
  1. **`CERT.3.2.K2` (Stage 1 only, short — `bramcohen/carbon-3-cert-k2`)**:
     - `docs/reduction/Carbon3KeygenTopK2.md`: confirms **YES (100% true)** — `.sign`'s top/HT3 phase (`0x1000 → 0x5808 → 0x1010`, `BootProof.topCall sk m`) and `mark` issue `Asked.calls h (Top.root Top.scanFull sk) ⊆ kread sk h` (zero dependence on `m` in any top query, and zero reads outside `kread`; `SaltWire.seed z` happens strictly later at `0x1154..0x11a0` after `(tree, mark)` have already returned at `0x1010`). Gives exact definitions of `tree₀ sk m kv` and `mark₀ sk kv` from `hOfKeyView kv` and 4-step proof that all 3 fields of `SignLogCapLocalWitness2752.Witness` hold at every `g` sharing `keyView sk g = kv` (`0` binary bytes `measured`; `1` module, `75–120` LoC `estimated`, `15–30 s` VM build `estimated`).
  2. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**:
     - `docs/reduction/Carbon3StageCoupling.md` + `tools/falsify_stage_coupling.py` (`6/6` suites passing in `0.387–0.431 s` `measured`).
     - Complete Lean-ready worked proofs for all 4 `hcouple` premises (`Owner` `b = 1` via two-step `ordinalCoupleEquiv` + `Fair.fill` into `Tape Node Ans w`; `HT0..2` `b := htResidueDensity` via `expect_residue_density_le` + `levels_ideal_moment_le` on `Salt.Levels`) under `StageTraceCyl` keygen-read (`kread` / `keyView`) conditioning, including mandatory `offerHitWithin O_s ∧ noRefusal14BeforeHit` guard inside `Good0`/`Good1` (`0` binary bytes `measured`; `3` modules, `340–490` LoC `estimated`, `65–120 s` VM build `estimated`).
  3. **Census `9.3` (`ReachedPaidCells` + §8 `offerCarry` over `EligiblePaid`), `9.4.2` (`resultAcross`), & `7.8.5.5.1` (`Carbon3HTRootHeadroom785.md`, adopted in `4ef7cfb19e`)**:
     - `bramcohen/carbon-3-reached-paid-cells` @ `a3b8ea00371815cb982a5f9610fc129ebe10b669`.
  4. **Census `7.7.3.3.2.2` (`OwnerWalkLive` + pinned `Φ_ord`)**:
     - `bramcohen/carbon-3-owner-walk-live` @ `705ff9f5073827ff907e288adc44304d3f17fa30` (compiled @ `669911cfd7`).
