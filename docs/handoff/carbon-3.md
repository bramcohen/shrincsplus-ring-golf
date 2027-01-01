# Carbon-3 Live Handoff — `R.5.4` Stage 2 Updated with Corrected `W3` (`EligiblePaid.moveAway`) & `H`-Completion `R.14.1` Congruences

- **Agent**: `carbon-3` (math-only)
- **Active Branch**: `bramcohen/carbon-3-r54-goodat-upgrade` (based on `origin/main` @ `392d49252324b179ae3e5e49eb9ccc72cdf3564f`)
- **Status**: **ALL QUEUED ITEMS COMPLETE** — Stage 2 note [Carbon3GoodAtNormalizedR54.md](../reduction/Carbon3GoodAtNormalizedR54.md) and `5/5` falsifier suites in `tools/falsify_r54_goodat_upgrade.py` updated to state the corrected `W3` form (`g6r7` `ReaderSearchPublicAudit2752.md` / `astra-w23` `d288a6bc05`) and the `H`-completion + signing-salt qualifications (`NonceOverlayCarry2752.md`, `NonceOverlayCache2752.md`).

## Latest Completed Deliverables

1. **Corrected Stage 2 Note & Falsifier for `R.5.4` / `astra-w23-normalized` @ `d288a6bc05` (`bramcohen/carbon-3-r54-goodat-upgrade`)**:
   - **Live hygiene & compile status on `d288a6bc05` (`79` modules, `7,329` LoC over `7a34c2691b`)**: `0` forbidden tokens, all `79` in `lakefile.toml`, `#print axioms` in `79/79`, and all earlier `B1`–`B3` `MemberTab` & `MarkedPair` compile issues resolved (`Suite G1`).
   - **Corrected `W3` Form Stated Cleanly Across Stage 1 & Stage 2 (§§1, 3, 5.1, 6 + Suite `G4`)**:
     * Keep `EligiblePaid`'s unmodified `DirectGate.Direct` conjunct: while a *fixed* `x : Paid` fails direct agreement when an owner-`p₀` `Direct` cell changes, existential `F₀.higher` and `offerCarry` (`DirectAgreement`, `R.13.7`) **hold** via `EligiblePaid.moveAway` (`firstPaid` zero-history witness `y : Paid` on `b q := if DirectGate.Direct q then g q else x.h q`).
     * Updated Suite `G4` in `tools/falsify_r54_goodat_upgrade.py` to include all `dep = False` first-trial witnesses (`ModelPaidRun(1, 5, hz, False)` with leaves `59` and carry `14`), verifying `100%` `DirectAgreement` and existential carry equivalence (`NoncePublicClosure2752`) across `729/729` `Away p₀` pairs and `810` runs.
   - **Corrected `H`-Completion & Full 256-Bit `signing.salt` Fix for `R.14.1` (§§5.2, 7.1–7.3 + Suite `G5`)**:
     * Routes `Keeps` reads for ordinary overlays `g` through the auxiliary completion `H q := if q ∈ freeP G.fams G.Δ G.sk then g q else G.T q` (`H q = h q → g q = h q` on `D`, avoiding false `Keeps G D g` claims at genuine salt cells), projects present-rank vector agreement to `orderedCache` / `quarterExam` (`Trap W4`, `15,552/15,552` overlay shifts), states the explicit full 256-bit `(d.row v).signing.salt = (d.row t).signing.salt` hypothesis for `P.fixedTable` off `A`, and supplies it in §7.3 via `posteriorSalt` (`(obsHead_fresh r).1 = starts (A_salt r)` by `rfl` in `Carbon3PosteriorKernelR13.md` §3.2–3.3) + `(dk.fiberEquiv … ⟨s, rfl⟩).2`.
2. **`R.13.2.2` (Stage 1 + Stage 2 complete — `bramcohen/carbon-3-r13-posterior-kernel` @ `0193e4ac5180e53bf8e4e516ba66f74c4f89282c`)**.
3. **`CERT.3.2.K2` (Stage 1 + Stage 2 + §3 Supplier Map complete — `bramcohen/carbon-3-cert-k2` @ `c81da63030ed496a9f483a0be8a6a289fb89fd97`)**.
4. **`CERT.3.2.6.1–4` Stage Coupling (`hcouple`, Stage 1 + Stage 2 complete — `bramcohen/carbon-3-stage-coupling` @ `55e8226a094a55bbd89d6dc392c081bb7f119b8b`)**.
